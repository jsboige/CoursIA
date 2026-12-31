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
// Pourquoi `server.fs.allow` : quand `slides/node_modules` est une jonction vers
// un autre clone (installation habituelle en worktree), Vite sert les fichiers
// par leur chemin reel, hors des racines de Slidev -- les polices KaTeX sont
// refusees en 403 et KaTeX retombe sur Times New Roman (#36163, mesure du
// 31/12/2026, deck 06). On autorise donc le chemin reel de `slides/node_modules`,
// resolu par `realpath` pour suivre la jonction, jamais un chemin en dur.
//
// Note : la configuration est empaquetee par Vite ; `import.meta.url` y pointe sur
// l'emplacement du bundle, pas sur ce fichier, donc on part de l'argument d'entree.
import { realpathSync } from "node:fs";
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

// Chemin reel de `slides/node_modules` (jonction suivie) : Vite sert par chemin
// reel, `server.fs.allow` doit donc contenir la cible, pas le lien (#36163).
let nodeModulesReel: string | undefined;
try {
  nodeModulesReel = realpathSync(resolve(deckDir, "../node_modules"));
} catch {
  nodeModulesReel = undefined; // pas d'installation : rien a autoriser, Slidev echouera de toute facon
}

export default {
  cacheDir,
  server: { fs: { allow: nodeModulesReel ? [nodeModulesReel] : [] } },
};
