import json

p = "D:/Dev/CoursIA-act02/MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-02-Freq-Sev-Hierarchique-Rust.ipynb"
with open(p, encoding="utf-8") as f:
    nb = json.load(f)

cell = nb["cells"][24]
src = "".join(cell["source"]) if isinstance(cell["source"], list) else cell["source"]

old_top = """// --- Section 11 rejouee a armes egales : montants individuels, 20 replicats par tau ---
// Vraisemblance sur les montants individuels (et non les sommes) ; sigma geles
// ou appris pour les trois strategies. lam_true recalcule ici (cellule 6,
// memes tirages initiaux) : le kernel ne conserve pas toujours les let de
// cellules precedentes apres un restart.
let lam_true: Vec<f64> = {
    let mut r0 = Rng(20260825);
    let eta: Vec<f64> = (0..K).map(|_| r0.normal()).collect();
    eta.iter().map(|&e| LAMBDA_TOTAL * (CV_LAMBDA * e - CV_LAMBDA * CV_LAMBDA / 2.0).exp()).collect()
};

"""
assert old_top in src, "bloc lam_true de tete introuvable"
src = src.replace(old_top, "// --- Section 11 rejouee a armes egales : montants individuels, 20 replicats par tau ---\n// Vraisemblance sur les montants individuels (et non les sommes) ; sigma geles\n// ou appris pour les trois strategies. lam_true est recalcule dans generer_fair\n// (cellule 6, memes tirages initiaux) : evcxr ne conserve pas les let de\n// niveau superieur quand des fn sont intercalees.\n", 1)

old_sig = "fn generer_fair(tau: f64, seed: u64, sigma_known: bool) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, f64, f64) {\n    let mut r = Rng(seed);"
new_sig = """fn generer_fair(tau: f64, seed: u64, sigma_known: bool) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, f64, f64) {
    // Vraies intensites de frequence : memes tirages que la cellule 6.
    let lam_true: Vec<f64> = {
        let mut r0 = Rng(20260825);
        let eta: Vec<f64> = (0..K).map(|_| r0.normal()).collect();
        eta.iter().map(|&e| LAMBDA_TOTAL * (CV_LAMBDA * e - CV_LAMBDA * CV_LAMBDA / 2.0).exp()).collect()
    };
    let mut r = Rng(seed);"""
assert old_sig in src, "signature generer_fair introuvable"
src = src.replace(old_sig, new_sig, 1)

cell["source"] = src
with open(p, "wb") as f:
    f.write((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
print("patched2 ok")
