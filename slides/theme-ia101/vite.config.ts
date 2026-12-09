// Un cache Vite par serveur Slidev, pose une fois pour les 19 decks.
//
// Slidev ne lit un `vite.config.*` que dans ses racines (le theme, les addons,
// la racine du deck) : `slides/vite.config.ts` serait ignore, alors que tout deck
// porte ce theme. C'est donc ici que vit la configuration commune.
//
// Pourquoi un cache par port : des que Slidev se croit installe globalement --
// ce qui est notre cas, le binaire vivant sous `slides/node_modules` -- il force
// `cacheDir` sur `node_modules/@slidev/cli/node_modules/.vite`, partage par tous
// les serveurs lances depuis `slides/`. Sur Windows, deux re-optimisations
// simultanees font echouer le renommage
//   deps_temp_* -> deps
// avec `EPERM: operation not permitted` (mesure du 2026-12-09 : trois decks servis
// en parallele, quatre dossiers `deps_temp_*` orphelins laisses sur place).
// Un cache par port supprime la course : chaque serveur ecrit dans le sien, et
// relancer un deck sur le meme port reutilise son cache.
//
// Note : la configuration est empaquetee par Vite ; `import.meta.url` y pointe sur
// l'emplacement du bundle, pas sur ce fichier, donc on part de l'argument d'entree.
import { dirname, resolve } from "node:path";

function portFromArgv(argv: string[]): string {
  const i = argv.findIndex((a) => a === "--port" || a === "-p");
  if (i !== -1 && argv[i + 1]) return argv[i + 1];
  const inline = argv.find((a) => a.startsWith("--port="));
  return inline ? inline.slice("--port=".length) : "3030";
}

const entry = process.argv.slice(2).find((a) => !a.startsWith("-"));
const deckDir = entry ? resolve(process.cwd(), dirname(entry)) : process.cwd();
const cacheDir = resolve(deckDir, `../node_modules/.vite-deck-${portFromArgv(process.argv)}`);

export default { cacheDir };
