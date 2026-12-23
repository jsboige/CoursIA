"""Compare deux SVG dans Chromium sur une page blanche de 595 × 842 pixels."""

import asyncio
import json
import shutil
import sys

from playwright.async_api import async_playwright


COMPARER = """async ([naif, assemble]) => {
    const largeur = 595, hauteur = 842;
    async function rasteriser(svg) {
        const url = URL.createObjectURL(new Blob([svg], {type: "image/svg+xml"}));
        try {
            const image = new Image();
            image.src = url;
            await image.decode();
            const toile = document.createElement("canvas");
            toile.width = largeur;
            toile.height = hauteur;
            const contexte = toile.getContext("2d");
            contexte.fillStyle = "white";
            contexte.fillRect(0, 0, largeur, hauteur);
            contexte.drawImage(image, 0, 0);
            const rgba = contexte.getImageData(0, 0, largeur, hauteur).data;
            return new Uint32Array(rgba.buffer);
        } finally {
            URL.revokeObjectURL(url);
        }
    }

    const a = await rasteriser(naif), b = await rasteriser(assemble);
    let encreA = 0, encreB = 0, ecarts = 0, premier = -1;
    for (let i = 0; i < a.length; i++) {
        if (a[i] !== 0xffffffff) encreA++;
        if (b[i] !== 0xffffffff) encreB++;
        if (a[i] !== b[i]) {
            if (ecarts === 0) premier = i;
            ecarts++;
        }
    }
    return {encreA, encreB, ecarts, x: premier % largeur, y: Math.floor(premier / largeur)};
}"""


async def verifier_rendu(naif: str, assemble: str) -> int:
    """Renvoie le nombre de pixels non blancs du rendu naïf, identique au rendu assemblé, ou refuse le rendu."""
    chromium = shutil.which("chromium") or shutil.which("chromium-browser")
    async with async_playwright() as playwright:
        navigateur = await playwright.chromium.launch(executable_path=chromium)
        page = await navigateur.new_page(offline=True)
        resultat = await page.evaluate(COMPARER, [naif, assemble])
        await navigateur.close()

    if not resultat["encreA"] or not resultat["encreB"]:
        raise ValueError(
            f"Rendu vide : {resultat['encreA']} pixels non blancs côté naïf, "
            f"{resultat['encreB']} côté assemblé."
        )
    if resultat["ecarts"]:
        raise ValueError(
            f"{resultat['ecarts']} pixels différents, premier écart "
            f"en ({resultat['x']}, {resultat['y']})."
        )
    return resultat["encreA"]


if __name__ == "__main__":
    documents = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    try:
        print(asyncio.run(verifier_rendu(documents["naif"], documents["assemble"])))
    except ValueError as erreur:
        sys.exit(str(erreur))
