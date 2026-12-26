import pandas as pd
import os

# Colonnes réellement présentes dans les CSV livrés (ateliers-avances/data_metier_csv) :
# Base consultants.csv       -> Nom, Poste, Expériences clés, Compétences, ...
# Fiches de poste client.csv -> Titre, Description brute, Secteur, ...
COLONNE_NOM_CONSULTANT = 'Nom'
COLONNE_POSTE_CONSULTANT = 'Poste'
COLONNE_TITRE_POSTE = 'Titre'

# Emplacements possibles du dossier de CSV : le premier existant est retenu.
# La copie de l'atelier a les CSV dans un dossier voisin, la copie "Corrections"
# les lit dans le dossier de l'atelier (lien du README de cette copie).
DOSSIERS_CSV_CANDIDATS = (
    os.path.join('..', 'data_metier_csv'),
    os.path.join('..', '..', '..', 'ateliers-avances', 'data_metier_csv'),
)


def trouver_dossier_csv(script_dir):
    """Renvoie le premier dossier de CSV existant parmi les emplacements connus."""
    for relatif in DOSSIERS_CSV_CANDIDATS:
        candidat = os.path.normpath(os.path.join(script_dir, relatif))
        if os.path.isdir(candidat):
            return candidat
    return None


def preparer_donnees_pour_dc():
    """
    Charge les données des consultants et des fiches de poste,
    permet à l'utilisateur de faire une sélection et affiche
    les informations prêtes à être utilisées dans un prompt LLM.
    """
    # Construire les chemins relatifs au script actuel
    script_dir = os.path.dirname(os.path.abspath(__file__))
    csv_dir = trouver_dossier_csv(script_dir)

    if csv_dir is None:
        print("Erreur : le dossier des fichiers CSV n'a pas été trouvé.")
        for relatif in DOSSIERS_CSV_CANDIDATS:
            print(f"  Emplacement recherché : {os.path.normpath(os.path.join(script_dir, relatif))}")
        return

    consultants_path = os.path.join(csv_dir, 'Base consultants.csv')
    postes_path = os.path.join(csv_dir, 'Fiches de poste client.csv')

    # Charger les fichiers CSV
    try:
        df_consultants = pd.read_csv(consultants_path)
        df_postes = pd.read_csv(postes_path)
    except FileNotFoundError as e:
        print(f"Erreur : Un des fichiers CSV n'a pas été trouvé.")
        print(e)
        return

    # --- Sélection du consultant ---
    print("--- Liste des Consultants ---")
    print("(la sélection se fait par le numéro de ligne, en commençant à 0)")
    print(df_consultants[[COLONNE_NOM_CONSULTANT, COLONNE_POSTE_CONSULTANT]])

    selected_consultant = None
    while selected_consultant is None:
        try:
            consultant_id = input("Entrez le nom ou le numéro du consultant à sélectionner : ")
            # Essayer de convertir en entier (sélection par numéro de ligne)
            try:
                consultant_index = int(consultant_id)
                if 0 <= consultant_index < len(df_consultants):
                    selected_consultant = df_consultants.iloc[consultant_index]
                else:
                    print("Numéro hors des limites. Veuillez réessayer.")
            # Sinon, traiter comme une sélection par nom
            except ValueError:
                result = df_consultants[df_consultants[COLONNE_NOM_CONSULTANT].str.contains(consultant_id, case=False, na=False)]
                if not result.empty:
                    if len(result) > 1:
                        print("Plusieurs consultants trouvés, veuillez être plus spécifique ou utiliser le numéro :")
                        print(result[[COLONNE_NOM_CONSULTANT, COLONNE_POSTE_CONSULTANT]])
                    else:
                        selected_consultant = result.iloc[0]
                else:
                    print("Aucun consultant trouvé avec ce nom. Veuillez réessayer.")
        except Exception as e:
            print(f"Une erreur est survenue : {e}")

    # --- Sélection de la fiche de poste ---
    print("\n--- Liste des Fiches de Poste ---")
    print("(la sélection se fait par le numéro de ligne, en commençant à 0)")
    print(df_postes[[COLONNE_TITRE_POSTE]])

    selected_poste = None
    while selected_poste is None:
        try:
            poste_id = input("Entrez le numéro ou le titre de la fiche de poste à sélectionner : ")
            # Essayer de convertir en entier (sélection par numéro de ligne)
            try:
                poste_index = int(poste_id)
                if 0 <= poste_index < len(df_postes):
                    selected_poste = df_postes.iloc[poste_index]
                else:
                    print("Numéro hors des limites. Veuillez réessayer.")
            # Sinon, traiter comme une sélection par titre
            except ValueError:
                result = df_postes[df_postes[COLONNE_TITRE_POSTE].str.contains(poste_id, case=False, na=False)]
                if not result.empty:
                    if len(result) > 1:
                        print("Plusieurs postes trouvés, veuillez être plus spécifique ou utiliser le numéro :")
                        print(result[[COLONNE_TITRE_POSTE]])
                    else:
                        selected_poste = result.iloc[0]
                else:
                    print("Aucun poste trouvé avec ce titre. Veuillez réessayer.")
        except Exception as e:
            print(f"Une erreur est survenue : {e}")


    # --- Affichage des informations pour le prompt ---
    print("\n" + "="*50)
    print("=== INFORMATIONS POUR LE PROMPT DE GÉNÉRATION DE DC ===")
    print("="*50 + "\n")

    print("--- PROFIL DU CONSULTANT ---")
    print(selected_consultant.to_string())

    print("\n" + "-"*50 + "\n")

    print("--- FICHE DE POSTE CLIENT ---")
    print(selected_poste.to_string())

    print("\n" + "="*50)
    print("Copiez-collez les informations ci-dessus dans votre LLM.")
    print("="*50)


if __name__ == "__main__":
    preparer_donnees_pour_dc()
