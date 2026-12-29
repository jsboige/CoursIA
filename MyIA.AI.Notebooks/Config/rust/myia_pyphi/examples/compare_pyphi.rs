//! Compare la crate a une sortie de `tools/pyphi_reference.py` : une ligne par ecart nouveau, puis le compte.
//! Code de sortie 1 s'il y a un ecart nouveau ; l'ecart documente dans le README est compte a part.
#[path = "../tests/compare/mod.rs"]
mod compare;

fn main() {
    let chemin = std::env::args().nth(1).expect("usage : compare_pyphi REFERENCE");
    let t0 = std::time::Instant::now();
    let r = compare::compare(&std::fs::read_to_string(&chemin).expect("reference illisible"));
    for l in r.nouveaux.iter().take(40) { println!("{l}"); }
    println!(
        "{} reseaux, {} phi ({} > 0), {} concepts, {} emergences, {} grains : {} ecarts nouveaux, {} connu, {:?}",
        r.reseaux, r.phi, r.phi_positifs, r.concepts, r.emergences, r.grains, r.nouveaux.len(), r.connus, t0.elapsed()
    );
    if !r.nouveaux.is_empty() { std::process::exit(1); }
}
