"""Contrats de l'évaluation hors invite des exemples de taxonomie."""
import http.client
import io
import json
import sys
import urllib.error

import pytest

from fallacy_detection import taxonomy_examples_eval as E

FAMILIES = {'x': {'fr': 'x', 'en': 'x'}, 'y': {'fr': 'y', 'en': 'y'}}


@pytest.fixture(scope='module')
def loaded():
    examples, families = E.load_examples(E.TAXONOMY)
    return examples, E.load_paired(E.PAIRED, families), families


def taxonomy_item(ident, family, lang='fr', text=None, depth=1):
    return {'set': 'taxonomy', 'id': ident, 'lang': lang, 'family': family,
            'text': text or ident, 'depth': depth}


def paired_items(pair, family='x'):
    return [{'set': 'paired', 'id': f'{pair}:{arm}', 'lang': 'fr', 'pair': pair, 'arm': arm,
             'family': family if arm == 'with_fallacy' else E.NONE, 'text': f'{pair} {arm}'}
            for arm in ('with_fallacy', 'without_fallacy')]


def answers(items, predictions):
    return {E.item_key(item): {'prediction': value} for item, value in zip(items, predictions)}


def test_taxonomy_count_and_languages(loaded):
    examples, _, families = loaded
    assert len(families) == 7
    assert isinstance(examples[0]['depth'], int)
    assert examples[0]['depth'] > 0
    assert families[examples[0]['family']]['desc_fr']
    assert families[examples[0]['family']]['desc_en']
    assert sum(x['lang'] == 'fr' for x in examples) == 1400
    assert sum(x['lang'] == 'en' for x in examples) == 1400
    assert len({E.item_key(x) for x in examples}) == 2800


def test_paired_set_has_55_pairs_with_one_arm_each(loaded):
    _, paired, families = loaded
    assert len(paired) == 110
    assert len({x['pair'] for x in paired}) == 55
    assert sum(x['family'] == E.NONE for x in paired) == 55
    assert all(x['family'] in families for x in paired if x['arm'] == 'with_fallacy')


def test_paired_set_rejects_a_missing_arm(tmp_path, loaded):
    _, _, families = loaded
    path = tmp_path / 'paired.jsonl'
    path.write_text(E.PAIRED.read_text(encoding='utf-8').splitlines()[0] + '\n', encoding='utf-8')
    with pytest.raises(ValueError, match='exactement un bras'):
        E.load_paired(path, families)


def test_prompt_offers_no_fallacy_and_is_stable(loaded):
    examples, paired, families = loaded
    prompt, labels = E.make_prompt(examples[0], families, 42)
    expected, _ = E.make_prompt(examples[0], families, 42)
    assert prompt == expected
    assert (prompt, labels) == E.make_prompt(examples[0], families, 42)
    expected_choices = "\n".join(
        f"{chr(65 + i)}. {E.NONE_TITLES[examples[0]['lang']] if label == E.NONE else families[label][examples[0]['lang']]}"
        for i, label in enumerate(labels))
    assert prompt == f"{E.INSTRUCTIONS[examples[0]['lang']]}\n{expected_choices}\n\n{examples[0]['text']}\n"
    assert sorted(labels) == sorted([*families, E.NONE])
    assert f"{chr(65 + labels.index(E.NONE))}. Aucun sophisme" in prompt
    assert examples[0]['text'] in prompt


def test_prompt_with_definitions_uses_language_and_leaves_none_unchanged(loaded):
    examples, _, families = loaded
    item = next(x for x in examples if x['lang'] == 'fr')
    prompt, labels = E.make_prompt(item, families, 42, definitions=True)
    for index, label in enumerate(labels):
        title = E.NONE_TITLES['fr'] if label == E.NONE else families[label]['fr']
        expected = f"{chr(65 + index)}. {title}"
        if label != E.NONE:
            expected += f" — {families[label]['desc_fr']}"
        assert expected in prompt
    assert 'desc_en' not in prompt


def test_both_arms_of_a_pair_get_the_same_prompt_frame(loaded):
    _, paired, families = loaded
    first, second = paired[0], paired[1]
    assert first['pair'] == second['pair'] and first['arm'] != second['arm']
    prompt_a, labels_a = E.make_prompt(first, families, 42)
    prompt_b, labels_b = E.make_prompt(second, families, 42)
    assert labels_a == labels_b
    assert prompt_a.replace(first['text'], '') == prompt_b.replace(second['text'], '')


def test_parse_choice_accepts_a_single_letter_only():
    labels = list('abcdefg') + [E.NONE]
    assert E.parse_choice('A.', labels) == 'a'
    assert E.parse_choice(' h ', labels) == E.NONE
    assert E.parse_choice('La réponse est A', labels) is None
    assert E.parse_choice('I', labels) is None
    assert E.parse_choice('', labels) is None


def test_overlap_counts_normalised_matches_by_language():
    examples = [taxonomy_item('1', 'x', text='L’Exemple  LONG'),
                taxonomy_item('1', 'x', lang='en', text='A long example')]
    result = E.overlap(examples, [{'text': "Voici l'exemple long ici", 'lang': 'fr'}])
    assert result['matched_examples'] == 1
    assert result['matched_by_lang'] == {'fr': 1, 'en': 0}
    assert result['matches'] == [{'id': '1', 'lang': 'fr'}]


def test_text_aware_accuracy_accepts_other_family_for_same_text_and_rejects_none():
    items = [taxonomy_item('1', 'x', text='Même', depth=3),
             taxonomy_item('2', 'y', text='même', depth=3),
             taxonomy_item('3', 'x', text='autre', depth=5)]
    records = answers(items, ['y', E.NONE, None])
    result = E.taxonomy_metrics(items, records, FAMILIES, 'fr', 42)
    assert result['family_accuracy']['k'] == 0
    assert result['family_accuracy_text_aware']['k'] == 1
    assert result['family_accuracy_text_aware']['n'] == 3


def test_depth_metrics_counts_and_values():
    items = [taxonomy_item('1', 'x', text='commun', depth=3),
             taxonomy_item('2', 'y', text='commun', depth=3),
             taxonomy_item('3', 'y', text='précis', depth=5)]
    result = E.taxonomy_metrics(items, answers(items, ['x', 'x', E.NONE]), FAMILIES, 'fr', 42)
    assert list(result['by_depth']) == ['3', '5']
    assert result['by_depth']['3']['n'] == 2
    assert result['by_depth']['3']['detection_recall']['value'] == 1
    assert result['by_depth']['3']['family_accuracy']['value'] == 0.5
    assert result['by_depth']['3']['family_accuracy_text_aware']['value'] == 1
    assert result['by_depth']['5']['family_accuracy_text_aware']['value'] == 0


def test_depth_text_aware_uses_families_from_other_depths():
    items = [taxonomy_item('1', 'x', text='partagé', depth=3),
             taxonomy_item('2', 'y', text='Partagé', depth=6)]
    result = E.taxonomy_metrics(items, answers(items, ['y', 'x']), FAMILIES, 'fr', 42)
    assert result['family_accuracy_text_aware']['value'] == 1
    assert result['by_depth']['3']['family_accuracy']['value'] == 0
    assert result['by_depth']['3']['family_accuracy_text_aware']['value'] == 1
    assert result['by_depth']['6']['family_accuracy_text_aware']['value'] == 1


def test_duplicate_texts_cap_text_only_accuracy():
    examples = [taxonomy_item('1', 'x', text='même'), taxonomy_item('2', 'y', text='Même'),
                taxonomy_item('3', 'y', text='autre')]
    result = E.duplicates(examples, 'fr')
    assert result['texts_with_conflicting_families'] == 1
    assert result['examples_in_conflict'] == 2
    assert result['accuracy_ceiling_for_text_only_classifier'] == pytest.approx(2 / 3)


def test_unparseable_counts_as_miss_and_partial_run_has_no_macro_f1():
    items = [taxonomy_item('1', 'x'), taxonomy_item('2', 'y')]
    records = answers(items, ['x', None])
    result = E.taxonomy_metrics(items, records, FAMILIES, 'fr', 42)
    assert result['unparseable'] == 1
    assert result['detection_recall']['value'] == 0.5
    assert result['families']['y']['family_accuracy']['value'] == 0
    assert result['macro_f1'] == 0.5
    assert result['macro_f1_ci95_stratified'] == [0.5, 0.5]
    partial = E.taxonomy_metrics(items, answers(items[:1], ['x']), FAMILIES, 'fr', 42)
    assert partial['completed'] == 1
    assert partial['macro_f1'] is None
    assert partial['macro_f1_ci95_stratified'] == []


def test_report_handles_missing_family_and_language():
    items = [taxonomy_item('1', 'x')]
    result = E.report(items, answers(items, ['x']), FAMILIES, [], 42)
    result.update(model={'requested': 'test', 'served_weights': 'test',
                         'announced_aliases': [], 'response_aliases': []},
                  provenance={'seed': 42}, measured_on=[])
    assert result['taxonomy']['fr']['macro_f1'] is None
    assert result['taxonomy']['fr']['macro_f1_ci95_stratified'] == []
    text = E.render_markdown(result, FAMILIES)
    assert 'famille absente' in text
    assert 'non mesurable (aucun exemple)' in text


def test_empty_family_is_shown_as_not_measured():
    measure = E.rate([], 42)
    assert E.confidence([], 42) == []
    assert (measure['value'], measure['ci95'], measure['ci95_wilson']) == (None, [], [])
    assert E.show(measure) == 'non mesuré'


def test_family_table_discloses_measured_and_expected_counts():
    items = [taxonomy_item('1', 'x'), taxonomy_item('2', 'x'), taxonomy_item('3', 'y')]
    result = E.report(items, answers(items[:1], ['x']), FAMILIES, [], 42)
    result.update(model={'requested': 'test', 'served_weights': 'test',
                         'announced_aliases': [], 'response_aliases': []},
                  provenance={'seed': 42}, measured_on=[])
    text = E.render_markdown(result, FAMILIES)
    assert '| x | 1 / 2 |' in text
    assert '| y | 0 / 1 |' in text


def test_always_fallacy_gets_full_recall_and_full_false_alarm():
    items = paired_items('p1') + paired_items('p2', 'y')
    result = E.paired_metrics(items, answers(items, ['x', 'x', 'x', 'x']), 42)
    assert result['recall_with_fallacy']['value'] == 1
    assert result['false_alarm_rate_sound']['value'] == 1
    assert result['recall_minus_false_alarm']['value'] == 0
    assert result['balanced_accuracy'] == 0.5
    assert result['family_accuracy_with_fallacy']['value'] == 0.5


def test_perfect_separation_and_unreadable_answers():
    items = paired_items('p1') + paired_items('p2')
    perfect = E.paired_metrics(items, answers(items, ['x', E.NONE, 'x', E.NONE]), 42)
    assert perfect['balanced_accuracy'] == 1
    assert perfect['discordant_pairs']['alarm_on_fallacy_only'] == 2
    assert perfect['false_alarm_rate_sound']['ci95'] == [0, 0]
    assert perfect['false_alarm_rate_sound']['ci95_wilson'][1] > 0.5
    unreadable = E.paired_metrics(items, answers(items, [None, None, 'x', E.NONE]), 42)
    assert unreadable['unparseable'] == 2
    assert unreadable['recall_with_fallacy']['value'] == 0.5
    assert unreadable['false_alarm_rate_sound']['value'] == 0.5


def test_incomplete_pair_is_left_out():
    items = paired_items('p1')
    result = E.paired_metrics(items, answers(items[:1], ['x']), 42)
    assert result['pairs_expected'] == 1
    assert result['pairs_completed'] == 0
    assert result['balanced_accuracy'] is None


def test_mcnemar_exact():
    assert E.mcnemar_p(0, 0) == 1
    assert E.mcnemar_p(5, 5) == 1
    assert E.mcnemar_p(10, 0) == pytest.approx(2 / 1024)


def test_predictions_are_encoded_in_source_order():
    items = [taxonomy_item('1', 'x'), taxonomy_item('2', 'y'), taxonomy_item('3', 'y')]
    encoded = E.encode_predictions(items, answers(items[:2], ['y', E.NONE]), FAMILIES)
    assert encoded['vectors'] == {'taxonomy_fr': '1n-'}
    assert encoded['legend']['1'] == 'y'


def test_confidence_reproducible():
    assert E.confidence([0, 1, 1], 42) == E.confidence([0, 1, 1], 42)


def test_macro_f1_interval_is_stratified_and_reproducible():
    pairs = [('x', 'x'), ('x', 'y'), ('y', 'y'), ('y', 'y')]
    interval = E.macro_f1_interval(pairs, ['x', 'y'], 42, draws=100)
    assert interval == E.macro_f1_interval(pairs, ['x', 'y'], 42, draws=100)
    assert 0 <= interval[0] <= interval[1] <= 1
    assert E.macro_f1_interval(pairs, ['x', 'y', 'z'], 42, draws=100) == []
    assert E.macro_f1_interval([('x', 'x'), ('y', 'y')], ['x', 'y'], 42, draws=100) == [1, 1]


IDENTITY = {'root': '/cache/models--GuilhermeCBR--Muse-Glimmer-1.5-30B-INT4-vLLM/snapshots/'
                    '27363bc1cb8edc7c5d9714588c00487a20b4c7c3',
            'weights': E.EXPECTED_WEIGHTS, 'revision': E.EXPECTED_REVISION,
            'aliases': ['alias', 'test']}


def test_served_identity_accepts_same_root_aliases(monkeypatch):
    payload = {'data': [{'id': 'test', 'root': IDENTITY['root']},
                        {'id': 'alias', 'root': IDENTITY['root']},
                        {'id': 'other', 'root': '/different'}]}
    monkeypatch.setattr(E.urllib.request, 'urlopen',
                        lambda *a, **k: io.BytesIO(json.dumps(payload).encode()))
    teacher = type('T', (), {'url': 'http://hub/v1/chat/completions', 'api_key': 'k',
                             'model': 'test'})()
    assert E.served_identity(teacher) == IDENTITY
    E.validate_identity(IDENTITY, 'test', 'alias')
    with pytest.raises(ValueError, match='alias'):
        E.validate_identity(IDENTITY, 'test', 'other')


@pytest.mark.parametrize('root', [None, '/different', IDENTITY['root'][:-1] + '0'])
def test_served_identity_rejects_missing_or_wrong_root(monkeypatch, root):
    payload = {'data': [{'id': 'test', 'root': root}]}
    monkeypatch.setattr(E.urllib.request, 'urlopen',
                        lambda *a, **k: io.BytesIO(json.dumps(payload).encode()))
    teacher = type('T', (), {'url': 'http://hub/v1/chat/completions', 'api_key': 'k',
                             'model': 'test'})()
    with pytest.raises(ValueError, match='Racine'):
        E.served_identity(teacher)


@pytest.mark.parametrize('exc,expected', [
    (ConnectionResetError(), True),
    (http.client.RemoteDisconnected(), True),
    (urllib.error.URLError('connexion refusée'), True),
    (TimeoutError(), True),
    (urllib.error.HTTPError('http://hub/v1/models', 503, 'indisponible', {}, None), True),
    (urllib.error.HTTPError('http://hub/v1/models', 429, 'saturé', {}, None), True),
    (urllib.error.HTTPError('http://hub/v1/models', 401, 'clef refusée', {}, None), False),
    (ValueError('Racine ou révision du modèle absente ou divergente'), False),
])
def test_transient_separates_a_cut_from_a_refusal(exc, expected):
    assert E.transient(exc) is expected


def cut_reader(readings, raises, cut_at):
    """Relit l'identité ; lève `raises` aux relectures dont le rang (1-based) est dans `cut_at`."""
    def served(teacher):
        readings.append(teacher)
        if len(readings) in cut_at:
            raise raises
        return IDENTITY
    return served


def test_reread_identity_waits_through_a_cut(monkeypatch):
    readings, waits = [], []
    monkeypatch.setattr(E, 'served_identity',
                        cut_reader(readings, http.client.RemoteDisconnected(), [1, 2]))
    monkeypatch.setattr(E, 'IDENTITY_SLEEP', waits.append)
    assert E.reread_identity('prof', 'après le lot') == IDENTITY
    assert readings == ['prof'] * 3
    assert waits == [E.IDENTITY_BACKOFF, E.IDENTITY_BACKOFF * 2]


def test_reread_identity_gives_up_after_the_last_wait(monkeypatch):
    readings, waits = [], []
    monkeypatch.setattr(E, 'served_identity', cut_reader(
        readings, ConnectionResetError(), range(1, E.IDENTITY_ATTEMPTS + 1)))
    monkeypatch.setattr(E, 'IDENTITY_SLEEP', waits.append)
    with pytest.raises(ConnectionResetError):
        E.reread_identity('prof', 'avant le lot')
    assert len(readings) == E.IDENTITY_ATTEMPTS == len(waits) + 1
    assert waits[0] == E.IDENTITY_BACKOFF and max(waits) == E.IDENTITY_BACKOFF_MAX


def test_reread_identity_never_waits_on_a_divergence(monkeypatch):
    readings, waits = [], []
    monkeypatch.setattr(E, 'served_identity', cut_reader(
        readings, ValueError('Racine ou révision du modèle absente ou divergente'), [1]))
    monkeypatch.setattr(E, 'IDENTITY_SLEEP', waits.append)
    with pytest.raises(ValueError, match='Racine'):
        E.reread_identity('prof', 'après le lot')
    assert len(readings) == 1 and waits == []


class Teacher:
    """Répond toujours la première lettre ; `failure` simule un incident."""

    calls = 0
    failure = None

    def __init__(self, model, reasoning_effort=None):
        pass

    def complete(self, prompt, **kwargs):
        type(self).calls += 1
        if self.failure == 'error':
            raise ConnectionResetError
        reason = 'length' if self.failure == 'length' else 'stop'
        return type('Reply', (), {'text': 'A', 'finish_reason': reason,
                                  'response_model': 'test'})()


@pytest.mark.parametrize('effort', [None, 'low'])
def test_reasoning_effort_is_sent_only_when_requested(monkeypatch, effort):
    sent = []

    def urlopen(request, **kwargs):
        sent.append(json.loads(request.data))
        return io.BytesIO(json.dumps({'choices': [{'message': {'content': 'A'},
                                                   'finish_reason': 'stop'}]}).encode())

    monkeypatch.setattr(E.urllib.request, 'urlopen', urlopen)
    E.HubTeacher(model='test', api_key='k', reasoning_effort=effort).complete('p')
    assert sent[0].get('reasoning_effort') == effort
    assert ('reasoning_effort' in sent[0]) is (effort is not None)


def run(tmp_path, monkeypatch, *extra):
    corpus = tmp_path / 'corpus.jsonl'
    corpus.write_text('{"text":"sample","lang":"fr"}\n', encoding='utf-8')
    monkeypatch.setattr(sys, 'argv', ['eval', '--corpus', str(corpus),
                        '--checkpoint', str(tmp_path / 'checkpoint.jsonl'),
                        '--report', str(tmp_path / 'out.json'), '--model', 'test', *extra])
    E.main()
    return json.loads((tmp_path / 'out.json').read_text(encoding='utf-8'))


@pytest.fixture
def teacher(monkeypatch):
    fake = type('Fake', (Teacher,), {})
    monkeypatch.setattr(E, 'HubTeacher', fake)
    monkeypatch.setattr(E, 'served_identity', lambda teacher: IDENTITY)
    return fake


def test_run_resumes_and_renders_the_report(tmp_path, monkeypatch, teacher):
    first = run(tmp_path, monkeypatch, '--limit', '3')
    assert first['calls']['answered'] == 3 and not first['complete']
    assert first['beats_verdict'] is None
    assert first['provenance']['prompt_variant'] == 'titles'
    second = run(tmp_path, monkeypatch, '--limit', '3')
    assert second['calls']['answered'] == 6
    assert teacher.calls == 6
    markdown = (tmp_path / 'out.md').read_text(encoding='utf-8')
    assert 'hors invite' in markdown
    assert "variante d'invite : `titles`" in markdown
    assert 'hors distribution' not in markdown
    assert 'Signalement, bras négatif' in markdown
    assert "absence de tout sophisme et son attribution ne sont pas vérifiées" in markdown
    assert "absence de tout sophisme" in second['paired_fr']['label_limitation']


def test_complete_run_publishes_recall_next_to_false_alarm(tmp_path, monkeypatch, teacher):
    result = run(tmp_path, monkeypatch, '--workers', '2')
    assert result['complete']
    assert result['calls'] == {'expected': 2910, 'answered': 2910, 'missing': 0, 'unparseable': 0}
    assert result['paired_fr']['pairs_completed'] == 55
    assert result['taxonomy']['fr']['macro_f1'] is not None
    assert len(result['predictions']['vectors']['taxonomy_en']) == 1400
    markdown = (tmp_path / 'out.md').read_text(encoding='utf-8')
    assert '| FR |' in markdown and '(n = 55)' in markdown


@pytest.mark.parametrize('failure,expected', [('length', 'tronquée'), ('error', 'ConnectionResetError')])
def test_failed_calls_are_not_checkpointed(tmp_path, monkeypatch, teacher, failure, expected):
    teacher.failure = failure
    with pytest.raises(RuntimeError, match=expected):
        run(tmp_path, monkeypatch, '--limit', '3')
    assert (tmp_path / 'checkpoint.jsonl').read_text(encoding='utf-8') == ''
    result = json.loads((tmp_path / 'out.json').read_text(encoding='utf-8'))
    assert result['calls']['missing'] == 2910


@pytest.mark.parametrize('actual', ['other-model', None])
def test_response_model_mismatch_stops_before_batch(tmp_path, monkeypatch, teacher, actual):
    def complete(self, prompt, **kwargs):
        type(self).calls += 1
        return type('Reply', (), {'text': 'A', 'finish_reason': 'stop',
                                  'response_model': actual})()
    teacher.complete = complete
    with pytest.raises(ValueError, match='Modèle de réponse divergent ou absent'):
        run(tmp_path, monkeypatch, '--limit', '10')
    assert teacher.calls == 1
    assert (tmp_path / 'checkpoint.jsonl').read_text(encoding='utf-8') == ''


def test_cut_at_the_final_identity_read_keeps_the_count(tmp_path, monkeypatch, teacher):
    def complete(self, prompt, **kwargs):
        type(self).calls += 1
        if type(self).calls > 1:
            raise ConnectionResetError
        return type('Reply', (), {'text': 'A', 'finish_reason': 'stop',
                                  'response_model': 'test'})()
    teacher.complete = complete
    readings, waits = [], []
    monkeypatch.setattr(E, 'served_identity',
                        cut_reader(readings, http.client.RemoteDisconnected(), [2]))
    monkeypatch.setattr(E, 'IDENTITY_SLEEP', waits.append)
    with pytest.raises(RuntimeError, match='ConnectionResetError'):
        run(tmp_path, monkeypatch, '--limit', '3')
    assert len(readings) == 3 and waits == [E.IDENTITY_BACKOFF]
    assert len((tmp_path / 'checkpoint.jsonl').read_text(encoding='utf-8').splitlines()) == 1


def test_weights_changed_during_the_measure_still_stop(tmp_path, monkeypatch, teacher):
    readings = []
    monkeypatch.setattr(E, 'served_identity', lambda teacher_: (
        readings.append(teacher_) or (IDENTITY if len(readings) == 1 else dict(IDENTITY, root='/autre'))))
    with pytest.raises(ValueError, match='changé pendant la mesure'):
        run(tmp_path, monkeypatch, '--limit', '1')
    assert len(readings) == 2


def test_other_announced_alias_is_stored(tmp_path, monkeypatch, teacher):
    def complete(self, prompt, **kwargs):
        return type('Reply', (), {'text': 'A', 'finish_reason': 'stop',
                                  'response_model': 'alias'})()
    teacher.complete = complete
    result = run(tmp_path, monkeypatch, '--limit', '1')
    row = json.loads((tmp_path / 'checkpoint.jsonl').read_text(encoding='utf-8'))
    assert row['response_model'] == 'alias'
    assert row['served_identity'] == IDENTITY
    assert result['model']['response_aliases'] == ['alias']
    assert result['model']['served_weights'].endswith(E.EXPECTED_REVISION)


def checkpoint_row(tmp_path, loaded):
    examples, _, families = loaded
    item = examples[0]
    _, labels = E.make_prompt(item, families, 42)
    corpus = tmp_path / 'corpus.jsonl'
    corpus.write_text('{"text":"sample","lang":"fr"}\n', encoding='utf-8')
    provenance = {'taxonomy_sha256': E.digest(E.TAXONOMY), 'corpus_sha256': E.digest(corpus),
                  'paired_sha256': E.digest(E.PAIRED), 'model': 'test',
                  'seed': 42, 'max_tokens': 1024, 'protocol': E.PROTOCOL,
                  'reasoning_effort': 'low', 'prompt_variant': 'titles'}
    return {'set': item['set'], 'id': item['id'], 'lang': item['lang'], 'order': labels,
            'reply': 'A', 'prediction': labels[0], 'finish_reason': 'stop',
            'response_model': 'test', 'served_identity': IDENTITY, 'provenance': provenance}


def test_checkpoint_accepts_consistent_content(tmp_path, monkeypatch, loaded):
    row = checkpoint_row(tmp_path, loaded)
    (tmp_path / 'checkpoint.jsonl').write_text(json.dumps(row) + '\n', encoding='utf-8')
    result = run(tmp_path, monkeypatch, '--report-only')
    assert result['taxonomy'][row['lang']]['completed'] == 1
    assert not result['complete']


@pytest.mark.parametrize('field,value,message', [
    ('id', 'not-in-corpus', 'inattendu'),
    ('finish_reason', 'length', 'tronquée'),
    ('response_model', 'other-model', 'divergent'),
    ('response_model', None, 'absent'),
    ('reply', None, 'incohérent'),
    ('prediction', 'something-else', 'incohérent'),
    ('order', [], 'incohérent'),
    ('provenance', {}, 'incompatible'),
])
def test_checkpoint_rejects_inconsistent_content(tmp_path, monkeypatch, loaded, field, value, message):
    row = checkpoint_row(tmp_path, loaded)
    row[field] = value
    (tmp_path / 'checkpoint.jsonl').write_text(json.dumps(row) + '\n', encoding='utf-8')
    with pytest.raises(ValueError, match=message):
        run(tmp_path, monkeypatch, '--report-only')


def test_checkpoint_without_final_newline_is_preserved(tmp_path, monkeypatch, teacher):
    checkpoint = tmp_path / 'checkpoint.jsonl'
    checkpoint.write_text('{"partial":true}', encoding='utf-8')
    before = checkpoint.read_bytes()
    with pytest.raises(ValueError, match='sans séparateur'):
        run(tmp_path, monkeypatch)
    assert checkpoint.read_bytes() == before


@pytest.mark.parametrize('collision', ['checkpoint.jsonl', 'corpus.jsonl'])
def test_output_collision_preserves_existing_file(tmp_path, monkeypatch, collision):
    (tmp_path / 'checkpoint.jsonl').write_text('existing evidence\n', encoding='utf-8')
    (tmp_path / 'corpus.jsonl').write_text('{"text":"sample","lang":"fr"}\n', encoding='utf-8')
    before = (tmp_path / collision).read_bytes()
    with pytest.raises(SystemExit):
        run(tmp_path, monkeypatch, '--report', str(tmp_path / collision))
    assert (tmp_path / collision).read_bytes() == before
