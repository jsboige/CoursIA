# Amorces Rust — une cellule exécutée par bibliothèque sans carnet fusionné

> REFERENCE — vivante — dernière révision 2026-12-22
>
> **Provenance** : annexe de [rust-ecosystem-map.md](rust-ecosystem-map.md), section « Correspondance qualifiée — stations 1 à 3 » ([#32250](https://github.com/jsboige/CoursIA/issues/32250)).

Ces cellules servent de point de départ aux carnets des stations 1 à 3 qui emploient une bibliothèque qu’aucun carnet Rust fusionné n’illustre encore. Elles se copient telles quelles.

**Exécution** : 22 décembre 2026, noyau `rust` (evcxr) sous Windows natif, chaque amorce dans un noyau neuf. Le texte sous chaque cellule est sa sortie. La durée comprend la compilation des crates. Chaque amorce porte un témoin : une valeur obtenue autrement, à laquelle le résultat est comparé.

## pathfinding

Affectation optimale, à la place de `scipy.optimize.linear_sum_assignment`. Témoin : le minimum sur les six permutations.

```rust
:dep pathfinding = "=4.17.0"
use pathfinding::prelude::{kuhn_munkres_min, Matrix};
let couts = Matrix::from_rows(vec![vec![4i64, 1, 3], vec![2, 0, 5], vec![3, 2, 2]]).unwrap();
let (total, affectation) = kuhn_munkres_min(&couts);
// Témoin : minimum sur les six permutations.
let perms = [[0usize,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
let force = perms.iter().map(|p| (0..3).map(|i| couts[(i, p[i])]).sum::<i64>()).min().unwrap();
println!("total = {total}, affectation = {affectation:?}, force brute = {force}");
assert_eq!(total, force);
```

Sortie (14,1 s) :

```text
total = 5, affectation = [1, 0, 2], force brute = 5
```

## statrs

Loi de Student et loi normale, à la place de `scipy.stats`. Témoin : les deux seuils sont les quantiles à 97,5 % des tables usuelles.

```rust
:dep statrs = "=0.19.1"
use statrs::distribution::{ContinuousCDF, StudentsT, Normal};
let t = StudentsT::new(0.0, 1.0, 10.0).unwrap();
println!("P(T10 <= 2.228138852) = {:.9}", t.cdf(2.228138852));
let n = Normal::new(0.0, 1.0).unwrap();
println!("P(Z <= 1.959963985) = {:.9}", n.cdf(1.959963985));
```

Sortie (47,5 s) :

```text
P(T10 <= 2.228138852) = 0.975000000
P(Z <= 1.959963985) = 0.975000000
```

## inference

Descente d’une divergence de Kullback-Leibler par Adam, à la place de `jax` et `numpyro`, puis marginale par passage de messages, à la place d’Infer.NET. Témoins : la loi cible retrouvée, et la marginale par énumération.

```rust
{
    // 1. Adam sur les logits d'une loi à 4 issues : on descend KL(q || p), gradient analytique ; témoin : q doit retrouver p.
    let p = [0.1f64, 0.2, 0.3, 0.4];
    let softmax = |t: &[f64; 4]| { let s: f64 = t.iter().map(|x| x.exp()).sum(); t.map(|x| x.exp() / s) };
    let (mut t, mut m, mut v) = ([0.0f64; 4], [0.0f64; 4], [0.0f64; 4]);
    for k in 1..=2000 {
        let q = softmax(&t);
        let l = [0, 1, 2, 3].map(|i| (q[i] / p[i]).ln());
        let kl: f64 = (0..4).map(|i| q[i] * l[i]).sum();
        for i in 0..4 {
            let g = q[i] * (l[i] - kl);
            m[i] = 0.9 * m[i] + 0.1 * g; v[i] = 0.999 * v[i] + 0.001 * g * g;
            t[i] -= 0.02 * (m[i] / (1.0 - 0.9f64.powi(k))) / ((v[i] / (1.0 - 0.999f64.powi(k))).sqrt() + 1e-8);
        }
        if k % 500 == 0 { println!("pas {k:>4} : KL = {kl:.3e}"); }
    }
    println!("q = {:.4?}", softmax(&t));
    assert!(softmax(&t).iter().zip(&p).all(|(a, b)| (a - b).abs() < 1e-3));
    // 2. Propagation de croyances sur une chaîne A - B - C ; témoin : marginale de B par énumération.
    let (a, c) = ([0.7f64, 0.3], [0.2f64, 0.8]);
    let f = [[0.9f64, 0.1], [0.3, 0.7]];
    let ab = [0, 1].map(|b| (0..2).map(|x| a[x] * f[x][b]).sum::<f64>());
    let cb = [0, 1].map(|b| (0..2).map(|z| f[b][z] * c[z]).sum::<f64>());
    let z = ab[0] * cb[0] + ab[1] * cb[1];
    let mut brut = [0.0f64; 2];
    for x in 0..2 { for b in 0..2 { for y in 0..2 { brut[b] += a[x] * f[x][b] * f[b][y] * c[y]; } } }
    let s = brut[0] + brut[1];
    println!("B par messages : {:.6}, par énumération : {:.6}", ab[0] * cb[0] / z, brut[0] / s);
    assert!((ab[0] * cb[0] / z - brut[0] / s).abs() < 1e-12);
};
```

Sortie (0,6 s) :

```text
pas  500 : KL = 4.441e-17
pas 1000 : KL = 2.220e-17
pas 1500 : KL = 2.220e-17
pas 2000 : KL = 0.000e0
q = [0.1000, 0.2000, 0.3000, 0.4000]
B par messages : 0.518847, par énumération : 0.518847
```

## dot

Automate écrit au format DOT, à la place de `graphviz`. Témoins : le nombre d’arcs relu dans le texte, et l’automate rejoué sur six mots. DOT reste du texte : pour une image, écrire le SVG dans la cellule.

```rust
use std::collections::BTreeMap;
{
    // Automate des mots binaires qui contiennent un nombre pair de 1, écrit en DOT puis relu.
    let delta: BTreeMap<(&str, char), &str> = [(("pair", '0'), "pair"), (("pair", '1'), "impair"), (("impair", '0'), "impair"), (("impair", '1'), "pair")].into();
    let mut dot = String::from("digraph automate {\n  rankdir=LR;\n  pair [shape=doublecircle];\n  impair [shape=circle];\n");
    for ((q, a), r) in &delta { dot += &format!("  {q} -> {r} [label=\"{a}\"];\n"); }
    dot += "}";
    println!("{dot}");
    assert_eq!(dot.matches(" -> ").count(), delta.len());
    let accepte = |mot: &str| mot.chars().fold("pair", |q, a| delta[&(q, a)]) == "pair";
    assert!(["", "0", "11", "0110", "1", "10"].iter().all(|m| accepte(m) == (m.matches('1').count() % 2 == 0)));
};
```

Sortie (0,9 s) :

```text
digraph automate {
  rankdir=LR;
  pair [shape=doublecircle];
  impair [shape=circle];
  impair -> impair [label="0"];
  impair -> pair [label="1"];
  pair -> pair [label="0"];
  pair -> impair [label="1"];
}
```

## bdd

Diagramme de décision binaire, à la place de `dd`. Témoin : le nombre de modèles compté sur la table de vérité.

```rust
:dep biodivine-lib-bdd = "=0.6.3"
use biodivine_lib_bdd::BddVariableSet;
let vars = BddVariableSet::new(&["a", "b", "c", "d"]);
let f = vars.eval_expression_string("((a & b) | (c & !d)) ^ (b <=> d)");
let compte = (0..16u32).filter(|m| { let v = |i: u32| m >> i & 1 == 1; let (a, b, c, d) = (v(0), v(1), v(2), v(3)); ((a && b) || (c && !d)) ^ (b == d) }).count();
println!("nœuds = {}, modèles = {}, table de vérité = {}", f.size(), f.exact_cardinality(), compte);
println!("un modèle : {}", f.sat_witness().unwrap());
println!("contradiction : {}", f.and(&f.not()).is_false());
```

Sortie (21,3 s) :

```text
nœuds = 9, modèles = 7, table de vérité = 7
un modèle : [1,0,0,0]
contradiction : true
```

## fancy-regex

Expression récursive et anticipation, à la place de `regex`. Témoins : `aab` et `abab` refusés pour le langage aⁿbⁿ, `113` refusé pour « les trois chiffres présents ».

```rust
:dep fancy-regex = "=0.21.0"
use fancy_regex::Regex;
let anbn = Regex::new(r"^(a\g<1>?b)$").unwrap();
for m in ["ab", "aabb", "aaabbb", "aab", "abab", ""] { println!("{:?} -> {}", m, anbn.is_match(m).unwrap()); }
let tous = Regex::new(r"^(?=.*1)(?=.*2)(?=.*3)[1-3]{3}$").unwrap();
for m in ["312", "113"] { println!("{:?} -> {}", m, tous.is_match(m).unwrap()); }
```

Sortie (23,8 s) :

```text
"ab" -> true
"aabb" -> true
"aaabbb" -> true
"aab" -> false
"abab" -> false
"" -> false
"312" -> true
"113" -> false
```

## clarabel

Programme quadratique puis cône du second ordre, à la place de `cvxpy`. Témoins : les deux optimums calculés à la main.

```rust
:dep clarabel = "=0.11.1"
use clarabel::algebra::*;
use clarabel::solver::*;
{
    // min 3x^2 + 2y^2 - x - 4y  avec  x = 2y,  -1 <= x, y <= 1
    let p = CscMatrix::from(&[[6., 0.], [0., 4.]]);
    let q = vec![-1., -4.];
    let a = CscMatrix::from(&[[1., -2.], [1., 0.], [0., 1.], [-1., 0.], [0., -1.]]);
    let b = vec![0., 1., 1., 1., 1.];
    let cones = [ZeroConeT(1), NonnegativeConeT(4)];
    let reglages = DefaultSettings { verbose: false, ..DefaultSettings::default() };
    let mut s = DefaultSolver::new(&p, &q, &a, &b, &cones, reglages).unwrap();
    s.solve();
    // Témoin : sur x = 2y l'objectif vaut 14 y^2 - 6 y, minimum en y = 3/14.
    println!("{:?} x = {:.6} y = {:.6} attendu {:.6} {:.6}", s.solution.status, s.solution.x[0], s.solution.x[1], 3. / 7., 3. / 14.);
}
```

Sortie (26,9 s) :

```text
Solved x = 0.428571 y = 0.214286 attendu 0.428571 0.214286
```

```rust
{
    // SOCP : min -x-y  avec ||(x, y)|| <= 1  ->  x = y = 1/sqrt(2)
    let p = CscMatrix::zeros((2, 2));
    let q = vec![-1., -1.];
    let a = CscMatrix::from(&[[0., 0.], [-1., 0.], [0., -1.]]);
    let b = vec![1., 0., 0.];
    let reglages = DefaultSettings { verbose: false, ..DefaultSettings::default() };
    let mut s = DefaultSolver::new(&p, &q, &a, &b, &[SecondOrderConeT(3)], reglages).unwrap();
    s.solve();
    println!("{:?} x = {:.6} y = {:.6} attendu {:.6}", s.solution.status, s.solution.x[0], s.solution.x[1], 1. / 2f64.sqrt());
}
```

Sortie (2,8 s) :

```text
Solved x = 0.707107 y = 0.707107 attendu 0.707107
```

## covariance

Stratégie d’évolution avec adaptation de la covariance, à la place de `cma`. Témoin : le minimum connu, (1, −2). L’amorce garde le cœur de la méthode, sans l’adaptation du pas.

```rust
:dep rand = "=0.9.2"
use rand::{rngs::StdRng, Rng, SeedableRng};
fn normale(rng: &mut StdRng) -> f64 { (-2.0 * (1.0 - rng.random::<f64>()).ln()).sqrt() * (std::f64::consts::TAU * rng.random::<f64>()).cos() }
/// Stratégie d'évolution (mu, lambda) en interface demander / dire, matrice de covariance en 2D.
struct Es { m: [f64; 2], c: [[f64; 2]; 2], sigma: f64, rng: StdRng }
impl Es {
    fn demander(&mut self, n: usize) -> Vec<[f64; 2]> {
        let l = { let a = self.c[0][0].sqrt(); let b = self.c[1][0] / a; [[a, 0.0], [b, (self.c[1][1] - b * b).max(1e-300).sqrt()]] };      // Cholesky
        (0..n).map(|_| { let z = [normale(&mut self.rng), normale(&mut self.rng)];
            [self.m[0] + self.sigma * l[0][0] * z[0], self.m[1] + self.sigma * (l[1][0] * z[0] + l[1][1] * z[1])] }).collect()
    }
    fn dire(&mut self, mut p: Vec<([f64; 2], f64)>) {
        p.sort_by(|a, b| a.1.total_cmp(&b.1)); p.truncate(p.len() / 2);
        let (vieux, k) = (self.m, p.len() as f64);
        self.m = [0, 1].map(|i| p.iter().map(|x| x.0[i]).sum::<f64>() / k);
        for i in 0..2 { for j in 0..2 {
            let rang = p.iter().map(|x| (x.0[i] - vieux[i]) * (x.0[j] - vieux[j])).sum::<f64>() / k / (self.sigma * self.sigma);
            self.c[i][j] = 0.7 * self.c[i][j] + 0.3 * rang;
        } }
    }
}
{
    // Minimum connu : (1, -2), valeur 0, pour une ellipse mal conditionnée et tournée.
    let f = |x: &[f64; 2]| { let (u, v) = (x[0] - 1.0, x[1] + 2.0); (u + v).powi(2) + 100.0 * (u - v).powi(2) };
    let mut es = Es { m: [0.0, 0.0], c: [[1.0, 0.0], [0.0, 1.0]], sigma: 1.0, rng: StdRng::seed_from_u64(42) };
    for _ in 0..80 { let p = es.demander(24); let notes = p.into_iter().map(|x| (x, f(&x))).collect(); es.dire(notes); }
    println!("minimum trouvé : ({:.6}, {:.6}), f = {:.2e}", es.m[0], es.m[1], f(&es.m));
    assert!((es.m[0] - 1.0).abs() < 1e-3 && (es.m[1] + 2.0).abs() < 1e-3);
};
```

Sortie (10,7 s) :

```text
minimum trouvé : (1.000077, -1.999960), f = 1.46e-7
```

## programmation-genetique

Régression symbolique par programmation génétique, à la place de `deap`. Témoin : l’arbre de Horner écrit à la main a une erreur nulle.

```rust
:dep rand = "=0.9.2"
use rand::{rngs::StdRng, Rng, SeedableRng};
#[derive(Clone, Debug)]
enum Expr { X, Cst(f64), Add(Box<Expr>, Box<Expr>), Mul(Box<Expr>, Box<Expr>) }
impl Expr {
    fn val(&self, x: f64) -> f64 { match self { Expr::X => x, Expr::Cst(c) => *c, Expr::Add(a, b) => a.val(x) + b.val(x), Expr::Mul(a, b) => a.val(x) * b.val(x) } }
    fn hasard(rng: &mut StdRng, prof: usize) -> Expr {
        if prof == 0 || rng.random_bool(0.3) { return if rng.random_bool(0.6) { Expr::X } else { Expr::Cst(rng.random_range(-2..=2) as f64) }; }
        let (a, b) = (Box::new(Expr::hasard(rng, prof - 1)), Box::new(Expr::hasard(rng, prof - 1)));
        if rng.random_bool(0.5) { Expr::Add(a, b) } else { Expr::Mul(a, b) }
    }
    fn muter(&self, rng: &mut StdRng) -> Expr {
        if rng.random_bool(0.25) { return Expr::hasard(rng, 2); }
        match self { Expr::Add(a, b) => Expr::Add(Box::new(a.muter(rng)), b.clone()), Expr::Mul(a, b) => Expr::Mul(a.clone(), Box::new(b.muter(rng))), e => e.clone() }
    }
}
{
    // Cible : x^4 + x^3 + x^2 + x sur 21 points de [-1, 1] ; sélection par tournoi, élitisme.
    let cible = |x: f64| x * (1.0 + x * (1.0 + x * (1.0 + x)));
    let erreur = |e: &Expr| (-10..=10).map(|i| { let x = i as f64 / 10.0; (e.val(x) - cible(x)).abs() }).sum::<f64>();
    // Témoin : l'arbre de Horner écrit à la main a une erreur nulle à l'arrondi près, l'arbre X non.
    let main = (0..3).fold(Expr::X, |e, _| Expr::Mul(Box::new(Expr::X), Box::new(Expr::Add(Box::new(Expr::Cst(1.0)), Box::new(e)))));
    assert!(erreur(&main) < 1e-12 && erreur(&Expr::X) > 1.0);
    let mut rng = StdRng::seed_from_u64(7);
    let mut pop: Vec<Expr> = (0..200).map(|_| Expr::hasard(&mut rng, 3)).collect();
    for g in 0..=40 {
        pop.sort_by(|a, b| erreur(a).total_cmp(&erreur(b)));
        if g % 10 == 0 { println!("génération {g:>2} : erreur {:.4}", erreur(&pop[0])); }
        let mut suite = vec![pop[0].clone()];
        while suite.len() < pop.len() { let t = (0..3).map(|_| rng.random_range(0..pop.len())).min().unwrap(); suite.push(pop[t].muter(&mut rng)); }
        pop = suite;
    }
    println!("meilleur : {:?}", pop[0]);
    assert!(erreur(&pop[0]) <= erreur(&Expr::X));
};
```

Sortie (10,1 s) :

```text
génération  0 : erreur 4.9500
génération 10 : erreur 2.6334
génération 20 : erreur 0.0000
génération 30 : erreur 0.0000
génération 40 : erreur 0.0000
meilleur : Mul(Add(Cst(1.0), X), Add(Mul(Mul(X, X), Add(Cst(0.0), X)), X))
```

## tournoi

Dilemme du prisonnier répété, à la place d’`axelrod`, et seuil d’escompte de la stratégie rancunière, à la place d’`ict`. Témoins : le score de TitForTat contre Defector compté à la main, et le seuil 0,5 encadré par deux sommes de gains escomptés.

```rust
type Strategie = fn(&[bool], &[bool]) -> bool;                    // (mes coups, ses coups) -> coopère ?
fn toujours_trahir(_: &[bool], _: &[bool]) -> bool { false }
fn donnant_donnant(_: &[bool], lui: &[bool]) -> bool { *lui.last().unwrap_or(&true) }
fn rancunier(_: &[bool], lui: &[bool]) -> bool { !lui.contains(&false) }
fn gain(moi: bool, lui: bool) -> i32 { match (moi, lui) { (true, true) => 3, (true, false) => 0, (false, true) => 5, (false, false) => 1 } }
fn partie(a: Strategie, b: Strategie, tours: usize) -> (i32, i32) {
    let (mut ha, mut hb, mut s) = (vec![], vec![], (0, 0));
    for _ in 0..tours { let (x, y) = (a(&ha, &hb), b(&hb, &ha)); s.0 += gain(x, y); s.1 += gain(y, x); ha.push(x); hb.push(y); }
    s
}
{
    let joueurs: [(&str, Strategie); 3] = [("TitForTat", donnant_donnant), ("Defector", toujours_trahir), ("Grudger", rancunier)];
    for (na, a) in joueurs { println!("{na:<10} {:?}", joueurs.iter().map(|(_, b)| partie(a, *b, 10).0).collect::<Vec<_>>()); }
    // Témoin : face à Defector sur 10 tours, TitForTat marque 0 + 9 x 1 et Defector 5 + 9 x 1.
    assert_eq!(partie(donnant_donnant, toujours_trahir, 10), (9, 14));
    // Seuil du rancunier : (T - R) / (T - P) = 0,5 ; vérifié en sommant les gains escomptés des deux côtés.
    let seuil = (5.0 - 3.0) / (5.0 - 1.0);
    for d in [0.45, 0.55] {
        let (cooperer, devier): (f64, f64) = ((0..400).map(|t| 3.0 * f64::powi(d, t)).sum(), 5.0 + (1..400).map(|t| f64::powi(d, t)).sum::<f64>());
        println!("facteur {d} : coopérer {cooperer:.4}, dévier {devier:.4}");
        assert_eq!(cooperer >= devier, d >= seuil);
    }
};
```

Sortie (0,6 s) :

```text
TitForTat  [30, 9, 30]
Defector   [14, 10, 14]
Grudger    [30, 9, 30]
facteur 0.45 : coopérer 5.4545, dévier 5.8182
facteur 0.55 : coopérer 6.6667, dévier 6.2222
```

## http

Appel d’un service HTTP du dépôt, à la place de `requests`. Témoins : une route absente et un port fermé.

```rust
:dep ureq = "2"
{
    match ureq::get("http://127.0.0.1:8191/health").call() {
        Ok(r) => println!("GET /health -> {} {}", r.status(), r.into_string().unwrap()),
        Err(e) => println!("GET /health -> erreur {e}"),
    }
    match ureq::get("http://127.0.0.1:8191/v1/models").call() {
        Ok(r) => println!("GET /v1/models -> {} {}", r.status(), r.into_string().unwrap()),
        Err(e) => println!("GET /v1/models -> erreur {e}"),
    }
    match ureq::get("http://127.0.0.1:8191/route-absente").call() {
        Ok(r) => println!("route absente -> {}", r.status()),
        Err(ureq::Error::Status(code, _)) => println!("route absente -> code {code}"),
        Err(e) => println!("route absente -> erreur {e}"),
    }
    match ureq::get("http://127.0.0.1:1/").call() {
        Ok(r) => println!("port fermé -> {}", r.status()),
        Err(e) => println!("port fermé -> erreur {:?}", e.kind()),
    }
}
```

Sortie (42,1 s) :

```text
GET /health -> 200 {"status":"healthy","model":"kokoro","device":"cuda","cuda_available":true,"gpu_name":"NVIDIA GeForce RTX 4090","gpu_memory_gb":0.0,"model_loaded":false,"idle_seconds":null,"idle_timeout":1200,"sample_rate":24000}
GET /v1/models -> 200 {"object":"list","data":[{"id":"tts-1","object":"model","created":1677610602,"owned_by":"system"},{"id":"tts-1-hd","object":"model","created":1677610602,"owned_by":"system"},{"id":"kokoro","object":"model","created":1677610602,"owned_by":"myia"}]}
route absente -> code 404
port fermé -> erreur ConnectionFailed
```
