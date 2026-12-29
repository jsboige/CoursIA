//! Compare la crate aux valeurs de `tools/pyphi_reference.py` : un ecart par ligne, puis le compte.
use myia_pyphi::*;
fn list(s: &str) -> Vec<usize> { if s == "-" { vec![] } else { s.split(',').map(|x| x.parse().unwrap()).collect() } }
fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut blocks: Vec<Vec<Vec<&str>>> = Vec::new();
    for l in text.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        if w[0] == "NET" { blocks.push(vec![]); }
        blocks.last_mut().unwrap().push(w);
    }
    let (mut nphi, mut ncon, mut neme, mut ngra, mut bad, mut pos) = (0, 0, 0, 0, 0, 0);
    let t0 = std::time::Instant::now();
    for (k, b) in blocks.iter().enumerate() {
        let h = &b[0];
        let n: usize = h[1].parse().unwrap();
        let bits = |s: &str| s.bytes().map(|c| (c - b'0') as usize).collect::<Vec<_>>();
        let cm: Vec<Vec<u8>> = bits(h[2]).chunks(n).map(|l| l.iter().map(|&x| x as u8).collect()).collect();
        let state = bits(h[3]);
        let nodes = list(h[4]);
        let vals: Vec<f64> = h[5..].iter().map(|x| x.parse().unwrap()).collect();
        let net = Network::new(vals.chunks(n).map(|l| l.to_vec()).collect(), cm);
        let sub = Subsystem::new(&net, &state, &nodes);
        let mut say = |what: &str, a: String, b: String| { if a != b { bad += 1; if bad < 40 { println!("cas {k} {what}: pyphi {b} / rust {a}  | n={n} cm={} etat={} noeuds={}", h[2], h[3], h[4]); } } };
        let f = |x: f64| format!("{x:?}");
        let g = |s: &str| format!("{:?}", s.parse::<f64>().unwrap());
        let mut cons = vec![]; let mut gra = vec![];
        for l in &b[1..] {
            match l[0] {
                "PHI" => { nphi += 1; let p = phi(&sub); if p > 0.0 { pos += 1 } say("phi", f(p), g(l[1])); say("atteint", (sub.reachable() as u8).to_string(), l[2].into()); }
                "CON" => cons.push(format!("{:?} {} {} {:?} {} {:?}", list(l[1]), g(l[2]), g(l[3]), list(l[4]), g(l[5]), list(l[6]))),
                "EME" => { neme += 1; let m = emergence(&net, &state); say("emergence", format!("{} {} {} {} {:?}", f(m.phi), f(m.micro_phi), f(m.emergence()), m.coarse_grain.py_partition().replace(' ', ""), m.system), format!("{} {} {} {} {:?}", g(l[1]), g(l[2]), g(l[3]), l[4], list(l[5]))); }
                "CPX" => { let mut v = complexes(&net, &state); v.push(major_complex(&net, &state)); let j = |x: &[usize]| if x.is_empty() { "-".to_string() } else { x.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(",") }; let a: Vec<String> = v.iter().map(|c| format!("{}={}", j(&c.nodes), f(c.phi))).collect(); let b: Vec<String> = l[1..].iter().map(|x| { let (p, q) = x.split_once('=').unwrap(); format!("{p}={}", g(q)) }).collect(); say("complexes", a.join(" "), b.join(" ")); }
                "EI" => { let e = effective_info(&net); let r: f64 = l[1].parse().unwrap(); if (e - r).abs() > 1e-12 { say("ei", f(e), g(l[1])) } }
                "GRA" => gra.push(format!("{} {}", l[1], g(l[2]))),
                _ => unreachable!(),
            }
        }
        let mine: Vec<String> = ces(&sub).iter().map(|c| format!("{:?} {} {} {:?} {} {:?}", c.mechanism, f(c.phi()), f(c.cause.phi), c.cause.purview, f(c.effect.phi), c.effect.purview)).collect();
        ncon += cons.len();
        say("ces", mine.join(" ; "), cons.join(" ; "));
        if !gra.is_empty() { ngra += gra.len(); let m: Vec<String> = phi_by_grain(&net, &state).iter().map(|x| format!("{} {}", x.size, f(x.phi))).collect(); say("grains", m.join(" ; "), gra.join(" ; ")); }
    }
    println!("{} reseaux, {nphi} phi ({pos} > 0), {ncon} concepts, {neme} emergences, {ngra} grains : {bad} ecarts, {:?}", blocks.len(), t0.elapsed());
}
