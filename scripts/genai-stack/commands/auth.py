#!/usr/bin/env python3
"""
commands/auth.py - Facade vers core/auth_manager.py

Sous-commandes :
    genai.py auth init              # Initialiser les tokens
    genai.py auth sync              # Synchroniser les environnements
    genai.py auth audit             # Audit de securite
    genai.py auth get-token         # Afficher le token actif
    genai.py auth reconstruct-env   # Reconstruire le .env
    genai.py auth check-endpoints   # La cle vLLM propagee authentifie-t-elle les endpoints des carnets ?
"""

import sys
from pathlib import Path

# Ajouter le parent au path pour les imports core/
_script_dir = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_script_dir))

from core.auth_manager import GenAIAuthManager


def register(subparsers):
    """Enregistre la sous-commande auth."""
    parser = subparsers.add_parser('auth', help='Gestion authentification')
    parser.add_argument('action',
                       choices=['init', 'sync', 'audit', 'get-token', 'reconstruct-env',
                                'check-endpoints'],
                       help='Action a executer')
    parser.add_argument('--force', action='store_true',
                       help='Forcer la regeneration (pour init)')
    parser.add_argument('--json', action='store_true',
                       help='Sortie JSON (pour audit et check-endpoints)')
    parser.add_argument('--raw', action='store_true',
                       help='Token brut (pour get-token)')
    parser.add_argument('--env-file', default=None,
                       help='Fichier .env contenant la cle propagee (pour check-endpoints)')
    parser.add_argument('--key-var', default='VLLM_API_KEY',
                       help='Nom de la variable de cle a verifier (pour check-endpoints)')
    parser.add_argument('--notebooks-root', default=None,
                       help='Racine des carnets a inspecter (pour check-endpoints)')
    parser.add_argument('--timeout', type=float, default=30.0,
                       help='Delai de sonde en secondes (pour check-endpoints)')


def execute(args) -> int:
    """Execute la commande auth en delegant a GenAIAuthManager."""
    manager = GenAIAuthManager()

    if args.action == 'init':
        if manager.config_file.exists() and not args.force:
            print("Configuration existante. Utilisez --force pour ecraser.")
            return 1
        manager.create_unified_config()
        manager.synchronize_credentials()
        return 0

    elif args.action == 'sync':
        result = manager.synchronize_credentials()
        return 0 if result else 1

    elif args.action == 'audit':
        report = manager.audit_security()
        if args.json:
            import json
            print(json.dumps(report.to_dict(), indent=2))
        else:
            print(f"\nRAPPORT D'AUDIT ({report.timestamp})")
            print("=" * 60)
            for loc in report.locations:
                status = "OK" if loc.is_valid else "FAIL" if loc.exists else "MISSING"
                print(f"[{status}] {loc.description}")
                print(f"   Path: {loc.path}")
            if report.inconsistencies:
                print("\nINCOHERENCES DETECTEES!")
                for inc in report.inconsistencies:
                    print(f" - {inc['path']}: {inc['issue']}")
            else:
                print("\nTous les systemes sont coherents.")
        return 0

    elif args.action == 'get-token':
        config = manager.load_config()
        if not config:
            print("Aucune configuration trouvee. Executez 'genai.py auth init'.")
            return 1
        if args.raw:
            token = config.get('raw_token', '')
        else:
            token = config.get('bcrypt_hash', '')
        if token:
            print(token)
            return 0
        print("Token non disponible.")
        return 1

    elif args.action == 'reconstruct-env':
        result = manager.reconstruct_env_file()
        return 0 if result else 1

    elif args.action == 'check-endpoints':
        return _check_endpoints(args)

    return 1


def _check_endpoints(args) -> int:
    """Verifie que la cle propagee authentifie les endpoints que les carnets designent.

    Codes de sortie : 0 compatible partout, 1 une cible refuse la cle (401/403),
    2 cle absente (mesure impossible), 3 une cible injoignable (mesure impossible).
    """
    from core import endpoint_auth

    racine = Path(args.notebooks_root) if args.notebooks_root else _racine_carnets()
    env_file = Path(args.env_file) if args.env_file else _env_genai()
    rapport = endpoint_auth.verifier(
        racine, env_file, cle_var=args.key_var, timeout=args.timeout
    )
    if getattr(args, 'json', False):
        import json
        print(json.dumps(rapport, indent=2))
    else:
        print(endpoint_auth.rendre_rapport(rapport))
    return endpoint_auth.code_sortie(rapport)


def _racine_carnets() -> Path:
    """La racine des carnets GenAI, deduite de l'emplacement du paquet."""
    return Path(__file__).resolve().parent.parent.parent.parent / 'MyIA.AI.Notebooks' / 'GenAI'


def _env_genai() -> Path:
    """Le .env GenAI (gitignore) qui porte les cles propagees."""
    return _racine_carnets() / '.env'


def main():
    """Point d'entree standalone."""
    import argparse
    parser = argparse.ArgumentParser(description="Gestion authentification GenAI")
    parser.add_argument('action',
                       choices=['init', 'sync', 'audit', 'get-token', 'reconstruct-env',
                                'check-endpoints'])
    parser.add_argument('--force', action='store_true')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--raw', action='store_true')
    parser.add_argument('--env-file', default=None)
    parser.add_argument('--key-var', default='VLLM_API_KEY')
    parser.add_argument('--notebooks-root', default=None)
    parser.add_argument('--timeout', type=float, default=30.0)
    args = parser.parse_args()
    sys.exit(execute(args))


if __name__ == "__main__":
    main()
