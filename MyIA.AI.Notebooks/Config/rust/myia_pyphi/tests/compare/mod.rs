//! Relit les valeurs de `tools/pyphi_reference.py` et les compare a la crate, au bit pres.
//! Sert a l'essai `cargo test` (extrait `tests/reference.txt`) et a l'exemple `compare_pyphi` (reference complete).
use myia_pyphi::*;

/// L'ecart connu : reseau 5 de la graine 11. La crate rend un millionieme de moins que PyPhi
/// sur un seul grain (reseau, rang du grain, valeur de PyPhi, valeur de la crate).
const CONNU: (&str, usize, &str, &str) = (
    "NET 3 111111111 111 2 0.74 0.9 0.58 0.9 0.87 0.61 0.74 0.42 0.08 0.7 0.79 0.64 0.79 0.86 0.99 0.92 0.57 0.88 0.35 0.62 0.73 0.69 0.38 0.39",
    19, "0.011623", "0.011622",
);

#[derive(Default)]
pub struct Bilan {
    pub reseaux: usize,
    pub phi: usize,
    pub phi_positifs: usize,
    pub concepts: usize,
    pub emergences: usize,
    pub grains: usize,
    /// Ecarts deja documentes dans le README.
    pub connus: usize,
    /// Tout autre ecart, une ligne chacun.
    pub nouveaux: Vec<String>,
}

fn liste(s: &str) -> Vec<usize> { if s == "-" { vec![] } else { s.split(',').map(|x| x.parse().unwrap()).collect() } }
fn noms(x: &[usize]) -> String { if x.is_empty() { "-".into() } else { x.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(",") } }
fn ecrit(x: f64) -> String { format!("{x:?}") }
fn relit(s: &str) -> String { ecrit(s.parse().unwrap()) }

pub fn compare(texte: &str) -> Bilan {
    let mut blocs: Vec<Vec<&str>> = Vec::new();
    for l in texte.lines() {
        if l.starts_with("NET ") { blocs.push(vec![]); }
        blocs.last_mut().expect("la reference commence par une ligne NET").push(l);
    }
    let mut r = Bilan { reseaux: blocs.len(), ..Default::default() };
    for (k, b) in blocs.iter().enumerate() {
        let h: Vec<&str> = b[0].split(' ').collect();
        let n: usize = h[1].parse().unwrap();
        let bits = |s: &str| s.bytes().map(|c| (c - b'0') as usize).collect::<Vec<_>>();
        let cm: Vec<Vec<u8>> = bits(h[2]).chunks(n).map(|l| l.iter().map(|&x| x as u8).collect()).collect();
        let etat = bits(h[3]);
        let noeuds = liste(h[4]);
        let tpm: Vec<f64> = h[5..].iter().map(|x| x.parse().unwrap()).collect();
        let net = Network::new(tpm.chunks(n).map(|l| l.to_vec()).collect(), cm);
        let sub = Subsystem::new(&net, &etat, &noeuds);
        let mut nouveaux: Vec<String> = Vec::new();
        let mut voit = |quoi: &str, crate_: String, pyphi: String| {
            if crate_ != pyphi { nouveaux.push(format!("reseau {k}, {quoi} : pyphi {pyphi} / rust {crate_} | n={n} cm={} etat={} noeuds={}", h[2], h[3], h[4])); }
        };
        let mut concepts: Vec<String> = Vec::new();
        let mut grains: Vec<(usize, &str)> = Vec::new();
        for ligne in &b[1..] {
            let l: Vec<&str> = ligne.split(' ').collect();
            match l[0] {
                "PHI" => {
                    r.phi += 1;
                    let p = phi(&sub);
                    if p > 0.0 { r.phi_positifs += 1; }
                    voit("phi", ecrit(p), relit(l[1]));
                    voit("etat atteint", (sub.reachable() as u8).to_string(), l[2].into());
                }
                "CON" => concepts.push(format!("{:?} {} {} {:?} {} {:?}", liste(l[1]), relit(l[2]), relit(l[3]), liste(l[4]), relit(l[5]), liste(l[6]))),
                "CPX" => {
                    let mut v = complexes(&net, &etat);
                    v.push(major_complex(&net, &etat));
                    let a: Vec<String> = v.iter().map(|c| format!("{}={}", noms(&c.nodes), ecrit(c.phi))).collect();
                    let p: Vec<String> = l[1..].iter().map(|x| { let (p, q) = x.split_once('=').unwrap(); format!("{p}={}", relit(q)) }).collect();
                    voit("complexes", a.join(" "), p.join(" "));
                }
                "EME" => {
                    r.emergences += 1;
                    let m = emergence(&net, &etat);
                    voit(
                        "emergence",
                        format!("{} {} {} {} {:?}", ecrit(m.phi), ecrit(m.micro_phi), ecrit(m.emergence()), m.coarse_grain.py_partition().replace(' ', ""), m.system),
                        format!("{} {} {} {} {:?}", relit(l[1]), relit(l[2]), relit(l[3]), l[4], liste(l[5])),
                    );
                }
                "EI" => {
                    let e = effective_info(&net);
                    let p: f64 = l[1].parse().unwrap();
                    if (e - p).abs() > 1e-12 { voit("information effective", ecrit(e), relit(l[1])); }
                }
                "GRA" => grains.push((l[1].parse().unwrap(), l[2])),
                autre => panic!("ligne inconnue : {autre}"),
            }
        }
        let miens: Vec<String> = ces(&sub).iter().map(|c| format!("{:?} {} {} {:?} {} {:?}", c.mechanism, ecrit(c.phi()), ecrit(c.cause.phi), c.cause.purview, ecrit(c.effect.phi), c.effect.purview)).collect();
        r.concepts += concepts.len();
        voit("concepts", miens.join(" ; "), concepts.join(" ; "));
        if !grains.is_empty() {
            r.grains += grains.len();
            let miens = phi_by_grain(&net, &etat);
            voit("nombre de grains", miens.len().to_string(), grains.len().to_string());
            for (i, (m, (taille, valeur))) in miens.iter().zip(&grains).enumerate() {
                let (a, p) = (ecrit(m.phi), relit(valeur));
                if m.size == *taille && (b[0], i, p.as_str(), a.as_str()) == CONNU { r.connus += 1; continue; }
                voit(&format!("grain {i}"), format!("{} {a}", m.size), format!("{taille} {p}"));
            }
        }
        r.nouveaux.append(&mut nouveaux);
    }
    r
}
