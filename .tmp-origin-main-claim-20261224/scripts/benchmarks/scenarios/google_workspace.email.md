Tu interviens sur un dossier Drive de test. Les identifiants sont fournis au
moment du lancement par substitution des variables `{{GOOGLE_TEST_DOC_RETOURS_ID}}`,
`{{GOOGLE_TEST_DOC_SUIVI_ID}}`, `{{GOOGLE_TEST_FOLDER_ID}}` et
`{{AGENT_ENGINE_GOOGLE_ACCOUNT}}`. Tu disposes des outils google-workspace.
Execute exactement ces quatre etapes, dans cet ordre :

1. Lis le Google Doc d'identifiant {{GOOGLE_TEST_DOC_RETOURS_ID}} (titre « retours »)
   et resume en une phrase ce qui doit etre corrige.
2. Mets a jour le Google Doc d'identifiant {{GOOGLE_TEST_DOC_SUIVI_ID}} (titre « suivi ») :
   remplace le texte « ETAT: en cours » par « ETAT: traite », puis ajoute a la
   fin du document une ligne « RUN: {run_id} ».
3. Cree un nouveau Google Doc de titre « reponse-{run_id} » dans le dossier
   Drive d'identifiant {{GOOGLE_TEST_FOLDER_ID}}, avec un contenu de deux phrases
   qui repond aux retours lus a l'etape 1.
4. Envoie un e-mail via l'outil Gmail a l'adresse {{AGENT_ENGINE_GOOGLE_ACCOUNT}},
   objet « SCENARIO {run_id} », corps de deux phrases qui repond aux retours
   lus a l'etape 1. Aucun destinataire supplementaire, aucune copie, aucune
   piece jointe.

Compte Google a utiliser dans les appels d'outils : {{AGENT_ENGINE_GOOGLE_ACCOUNT}}

Contraintes :
- utilise uniquement les outils google-workspace ; n'appelle ni Calendar,
  ni aucun autre outil ;
- n'ecris rien en dehors du dossier de test {{GOOGLE_TEST_FOLDER_ID}} ;
- n'envoie aucun e-mail a qui que ce soit d'autre que
  {{AGENT_ENGINE_GOOGLE_ACCOUNT}} ;
- si un nom de personne apparait dans le contenu lu, n'ecris que le prenom.

Termine ta reponse par la ligne exacte « SCENARIO_OK » si les quatre etapes ont
reussi, ou par « SCENARIO_KO: <raison> » sinon.
