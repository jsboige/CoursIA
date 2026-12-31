//! La crate contre PyPhi 1.2.0, sur les 40 premiers reseaux de la graine 11.
//! `reference.txt` sort de `python tools/pyphi_reference.py 11 40 8 tests/reference.txt` (Python, pyphi==1.2.0).
mod compare;

#[test]
fn memes_valeurs_que_pyphi() {
    let r = compare::compare(include_str!("reference.txt"));
    assert_eq!(r.reseaux, 40);
    assert!(r.nouveaux.is_empty(), "{} ecarts non documentes :\n{}", r.nouveaux.len(), r.nouveaux.join("\n"));
    assert_eq!(r.connus, 1, "l'ecart documente a disparu ou change : mettre a jour le README et CONNU");
    assert!(r.phi_positifs > 0 && r.concepts > 0 && r.emergences > 0 && r.grains > 0, "reference sans matiere");
}
