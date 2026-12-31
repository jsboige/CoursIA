"""Paquet régulier des producteurs ICT-Series (#8236).

Sans ce fichier, ``scripts/`` n'est qu'un paquet de namespace : le
``scripts/`` régulier de la racine du dépôt le masque quelle que soit
l'ordre de ``sys.path``, et ``from scripts.nf4_loading import ...`` dans
``tests/test_nf4_calibration.py`` échoue à la collecte (module introuvable).
"""
