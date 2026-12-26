# Veille — la conjecture d'Ultimate-L serait réfutée (préprint du 21/12/2026)

**Statut épistémique, en tête.** Revendication en circulation, **aucune validation
par les pairs à ce jour**. Préprint **v1**, auteur unique (Alejandro Poveda,
Departamento de Matemáticas, CUNEF Universidad, Madrid — affiliation portée par
l'article), 18 pages, déposé le **21/12/2026**, sans DOI ni journal. Cette note
est une veille datée : elle ne présente aucun résultat comme établi, et ne
promet aucun carnet.

Source lue : [arXiv:2612.36019](https://arxiv.org/abs/2612.36019) —
« The failure of the Ultimate-L conjecture », `math.LO`. Le préprint n'a pas
été déposé au gisement bibliographique (provenance et droits non établis) ;
seul l'URL arXiv est cité.

## 1. La revendication, datée

L'auteur écrit dans son résumé (verbatim, anglais de la source) :

> « We prove Tower Sealing from a supercompact cardinal and a proper class of
> Woodin cardinals. This implies that under Woodin's V = Ultimate-L there are
> no supercompact cardinals. In particular, Woodin's Ultimate-L conjecture
> fails. »

La chaîne argumentative, telle que l'article la présente :

1. **Main Theorem** (p. 1) : sous une classe de cardinaux de Woodin et un
   cardinal supercompact, le principe de Tower Sealing de Woodin tient ; la
   conjecture d'Ultimate-L est donc fausse, *selon l'auteur*.
2. **Theorem 2.1** : le résultat technique (implication de
   `□κ φ(a)` vers `φ(a)` dans les extensions génériques par les tours de
   stationary tower fondées sur un cardinal supercompact δ).
3. **Theorem 3.4 (Tower Sealing)** : sous δ supercompact et classe propre de
   cardinaux de Woodin, `1 ⊩P j(Γ∞) = Γ∞`.
4. **Corollary 3.8** : « There is no supercompact cardinal » (sous
   V = Ultimate-L).
5. **Corollary 3.9** : « The Ultimate-L Conjecture fails » — dernier énoncé
   de l'article, juste avant les remerciements.

L'article écrit lui-même que la preuve de la conjecture « would complete the
Inner Model Program » (p. 16) : c'est le programme des modèles internes que
le résultat déplacerait, si la preuve est validée. L'innovation technique
revendiquée est le **Lemma 2.17** (fragments d'extensions génériques par la
stationary tower récrits comme fragments d'extensions par un forcing assez
fermé). La preuve elle-même n'a pas été lue par la flotte : ni ce lot ni la
flotte ne sont qualifiés pour lire Lemma 2.17.

Deux recherches web le 23/12 vers 20:23Z ne retournaient que l'article :
aucune réaction indépendante trouvée à cette date. L'annuaire Open Logic
Problems (pages d'index relues le 23/12 vers 20:10Z) ne porte aucune entrée
« Ultimate-L » à cette date — à revérifier au prochain passage.

## 2. La forme logique de la conclusion

La conclusion n'est pas « les fondements changent » : c'est l'incompatibilité,
*selon la preuve de l'article*, entre V = Ultimate-L (qui affirme notamment
l'existence d'une classe propre de cardinaux de Woodin, la maximalité Π₂ de
Γ∞, et qui implique CH, V = HOD et l'axiome UA de Goldberg, selon la
Definition 3.6 de l'article) et l'existence d'un cardinal supercompact.
Tower Sealing, une fois établie, rendrait l'existence d'un supercompact
incompatible avec l'Ultimate-L. Le statut de chaque énoncé reste celui du
préprint : non validé par les pairs, v1.

## 3. Conséquence locale : rien ne bouge dans ce dossier

- **`COURSE-BUSY-BEAVER.md`** (même dossier) porte la ligne « grands
  cardinaux » et l'indépendance de BB(n) à ZFC. L'article ne parle pas de
  calculabilité : aucune borne du dossier ne bouge.
- **`MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-46-Conjecture-De-Vaught-Python.ipynb`**,
  cellule 1, distingue ce qui tombe sous l'hypothèse du continu et sans elle
  (formulation cardinale contre formulation « ensemble parfait » de la
  conjecture de Vaught). L'article, s'il est validé, impliquerait CH — ce
  qui rendrait ces deux formulations équivalentes *dans ce monde-là* — mais
  il ne dit rien sur la conjecture de Vaught ni sur son contre-exemple.

Aucun artefact exécutable, aucune formalisation, aucune expérience n'est
associée à l'article (mesure du lot : 0 occurrence de « Lean », « formaliz »,
« computab » sur les 813 lignes de texte extrait). Le dépôt n'a pas de
filière théorie des ensembles capable de porter tours stationnaires, HOD ou
modèles internes : distiller 18 pages de théorie du forcing produirait de la
paraphrase, pas un objet du cours.

**Prochaine relecture** : quand une réaction indépendante ou une version 2
du préprint existera (tampon de l'issue #34175 : 06/02/2027).
