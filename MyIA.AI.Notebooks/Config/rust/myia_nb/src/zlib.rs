//! `zlib.compress` de Python, octet pour octet.
//!
//! Plusieurs carnets mesurent une complexite par la longueur d'une chaine
//! compressee : `len(zlib.compress(donnees, 9))`. Pour que le jumeau Rust
//! affiche le meme nombre, il ne suffit pas d'ecrire un flux DEFLATE valide :
//! il faut les memes choix que zlib (chaines de hachage, evaluation paresseuse,
//! decoupe en blocs, departage des arbres de Huffman). Ce module porte la voie
//! par defaut de zlib 1.3 : fenetre de 32 Kio (`wbits = 15`), `memLevel = 8`,
//! strategie par defaut, appel unique sur toutes les donnees.
//!
//! - niveaux 1 a 3 : `deflate_fast`, sans evaluation paresseuse ;
//! - niveaux 4 a 9 : `deflate_slow` ; `-1` vaut 6, comme en Python ;
//! - le niveau 0 (blocs non compresses) n'est pas porte : la taille de ses
//!   blocs depend du tampon de sortie de l'appelant, pas de zlib.
//!
//! **Portee.** La reference est zlib 1.3.1 (Python 3.12 et 3.13 de python.org).
//! Un Python lie a zlib-ng (`zlib.ZLIB_RUNTIME_VERSION` finit par `zlib-ng`,
//! c'est le cas de Python 3.14 sous Windows) rend d'autres longueurs : ce module
//! ne les reproduit pas.
//!
//! **Origine.** Portage de `deflate.c` et `trees.c` de zlib 1.3.1, de Jean-loup
//! Gailly et Mark Adler. Ce fichier est une version **modifiee** : traduite en
//! Rust, reduite a la voie ci-dessus. La notice d'origine suit cette page.
//!
//! ```
//! use myia_nb::zlib::{compress, decompress};
//!
//! let flux = compress(b"abababababababab", 9);
//! assert_eq!(flux.len(), 12);
//! assert_eq!(decompress(&flux).unwrap(), b"abababababababab");
//! ```

// Notice de zlib (zlib.h), reprise telle quelle :
//
//   Copyright (C) 1995-2024 Jean-loup Gailly and Mark Adler
//
//   This software is provided 'as-is', without any express or implied
//   warranty.  In no event will the authors be held liable for any damages
//   arising from the use of this software.
//
//   Permission is granted to anyone to use this software for any purpose,
//   including commercial applications, and to alter it and redistribute it
//   freely, subject to the following restrictions:
//
//   1. The origin of this software must not be misrepresented; you must not
//      claim that you wrote the original software. If you use this software
//      in a product, an acknowledgment in the product documentation would be
//      appreciated but is not required.
//   2. Altered source versions must be plainly marked as such, and must not be
//      misrepresented as being the original software.
//   3. This notice may not be removed or altered from any source distribution.
//
//   Jean-loup Gailly        Mark Adler
//   jloup@gzip.org          madler@alumni.caltech.edu

const W_SIZE: usize = 1 << 15;
const MIN_MATCH: usize = 3;
const MAX_MATCH: usize = 258;
const MIN_LOOKAHEAD: usize = MAX_MATCH + MIN_MATCH + 1;
/// Distance maximale d'une reference : 262 octets sous la fenetre.
const MAX_DIST: usize = W_SIZE - MIN_LOOKAHEAD;
/// Une copie de trois octets plus loin que cela coute plus que trois litteraux.
const TOO_FAR: usize = 4096;
const HASH_SIZE: usize = 1 << 15;
/// Nombre de symboles qui ferme un bloc : `lit_bufsize - 1` pour `memLevel = 8`.
const SYM_END: usize = (1 << 14) - 1;

const L_CODES: usize = 286;
const D_CODES: usize = 30;
const BL_CODES: usize = 19;
const HEAP_SIZE: usize = 2 * L_CODES + 1;
const END_BLOCK: usize = 256;
const REP_3_6: usize = 16;
const REPZ_3_10: usize = 17;
const REPZ_11_138: usize = 18;

const EXTRA_L: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const EXTRA_D: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const EXTRA_BL: [u8; 19] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7];
/// Plus petite longueur de copie de chaque code de longueur.
const BASE_L: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
/// Plus petite distance de chaque code de distance.
const BASE_D: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
/// Ordre d'envoi des longueurs de l'arbre des longueurs (RFC 1951, 3.2.7).
const BL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

/// Reglages d'un niveau : `good`, `lazy`, `nice`, `chain` de `deflate.c`.
struct Config {
    good: usize,
    lazy: usize,
    nice: usize,
    chain: usize,
}

fn config(level: i32) -> Config {
    let (good, lazy, nice, chain) = match level {
        1 => (4, 4, 8, 4),
        2 => (4, 5, 16, 8),
        3 => (4, 6, 32, 32),
        4 => (4, 4, 16, 16),
        5 => (8, 16, 32, 32),
        6 => (8, 16, 128, 128),
        7 => (8, 32, 128, 256),
        8 => (32, 128, 258, 1024),
        _ => (32, 258, 258, 4096),
    };
    Config {
        good,
        lazy,
        nice,
        chain,
    }
}

fn length_code(len: usize) -> usize {
    BASE_L.iter().rposition(|&b| b as usize <= len).unwrap()
}

fn dist_code(dist: usize) -> usize {
    BASE_D.iter().rposition(|&b| b as usize <= dist).unwrap()
}

/// Renverse les `len` bits de poids faible : DEFLATE ecrit ses codes a l'envers.
fn bi_reverse(code: u32, len: u8) -> u32 {
    if len == 0 {
        0
    } else {
        code.reverse_bits() >> (32 - len as u32)
    }
}

/// Codes canoniques d'une liste de longueurs (RFC 1951, 3.2.2).
fn gen_codes(lens: &[u8]) -> Vec<u32> {
    let mut count = [0u32; 16];
    for &l in lens {
        count[l as usize] += 1;
    }
    count[0] = 0;
    let mut next = [0u32; 16];
    let mut code = 0;
    for bits in 1..16 {
        code = (code + count[bits - 1]) << 1;
        next[bits] = code;
    }
    lens.iter()
        .map(|&l| {
            if l == 0 {
                return 0;
            }
            let c = next[l as usize];
            next[l as usize] += 1;
            bi_reverse(c, l)
        })
        .collect()
}

/// Longueurs de l'arbre fixe des litteraux et longueurs (RFC 1951, 3.2.6).
fn static_ltree_lens() -> Vec<u8> {
    (0..288)
        .map(|n| match n {
            0..=143 => 8,
            144..=255 => 9,
            256..=279 => 7,
            _ => 8,
        })
        .collect()
}

/// Sortie bit a bit, poids faible d'abord.
#[derive(Default)]
struct BitWriter {
    out: Vec<u8>,
    buf: u64,
    n: u32,
}

impl BitWriter {
    fn send(&mut self, value: u32, length: u8) {
        self.buf |= (value as u64) << self.n;
        self.n += length as u32;
        while self.n >= 8 {
            self.out.push(self.buf as u8);
            self.buf >>= 8;
            self.n -= 8;
        }
    }

    /// Complete l'octet courant par des zeros.
    fn windup(&mut self) {
        if self.n > 0 {
            self.out.push(self.buf as u8);
        }
        self.buf = 0;
        self.n = 0;
    }
}

/// Un arbre de Huffman de zlib : longueurs de code et dernier symbole present.
struct Tree {
    lens: Vec<u8>,
    max_code: usize,
}

/// Couts du bloc en bits, avec l'arbre construit et avec l'arbre fixe.
#[derive(Default)]
struct Cost {
    opt: i64,
    fixed: i64,
}

/// `build_tree` puis `gen_bitlen` de `trees.c`.
///
/// Le tas est celui de zlib : a frequence egale, le sous-arbre le moins profond
/// sort d'abord, et c'est l'ordre du tas qui departage le reste.
fn build_tree(
    freq_in: &[u32],
    extra: &[u8],
    base: usize,
    max_length: usize,
    stree: Option<&[u8]>,
    cost: &mut Cost,
) -> Tree {
    let elems = freq_in.len();
    let mut freq = vec![0u32; 2 * elems + 1];
    freq[..elems].copy_from_slice(freq_in);
    let mut dad = vec![0usize; 2 * elems + 1];
    let mut lens = vec![0u8; 2 * elems + 1];
    let mut depth = vec![0u8; 2 * elems + 1];
    let mut heap = [0usize; HEAP_SIZE];
    let mut heap_len = 0;
    let mut heap_max = HEAP_SIZE;
    let mut max_code: i32 = -1;

    for n in 0..elems {
        if freq[n] != 0 {
            heap_len += 1;
            heap[heap_len] = n;
            max_code = n as i32;
        }
    }
    // Le format veut au moins un code de distance : zlib force deux symboles.
    while heap_len < 2 {
        let node = if max_code < 2 {
            max_code += 1;
            max_code as usize
        } else {
            0
        };
        heap_len += 1;
        heap[heap_len] = node;
        freq[node] = 1;
        cost.opt -= 1;
        if let Some(s) = stree {
            cost.fixed -= s[node] as i64;
        }
    }
    let max_code = max_code as usize;

    fn down(heap: &mut [usize], heap_len: usize, freq: &[u32], depth: &[u8], mut k: usize) {
        let smaller =
            |n: usize, m: usize| freq[n] < freq[m] || (freq[n] == freq[m] && depth[n] <= depth[m]);
        let v = heap[k];
        let mut j = k << 1;
        while j <= heap_len {
            if j < heap_len && smaller(heap[j + 1], heap[j]) {
                j += 1;
            }
            if smaller(v, heap[j]) {
                break;
            }
            heap[k] = heap[j];
            k = j;
            j <<= 1;
        }
        heap[k] = v;
    }

    for n in (1..=heap_len / 2).rev() {
        down(&mut heap, heap_len, &freq, &depth, n);
    }
    let mut node = elems;
    loop {
        let n = heap[1];
        heap[1] = heap[heap_len];
        heap_len -= 1;
        down(&mut heap, heap_len, &freq, &depth, 1);
        let m = heap[1];
        heap_max -= 1;
        heap[heap_max] = n;
        heap_max -= 1;
        heap[heap_max] = m;
        freq[node] = freq[n] + freq[m];
        depth[node] = depth[n].max(depth[m]) + 1;
        dad[n] = node;
        dad[m] = node;
        heap[1] = node;
        node += 1;
        down(&mut heap, heap_len, &freq, &depth, 1);
        if heap_len < 2 {
            break;
        }
    }
    heap_max -= 1;
    heap[heap_max] = heap[1];

    // Longueurs optimales, puis repli des codes trop longs sur `max_length`.
    let mut bl_count = [0i32; 16];
    let mut overflow = 0i32;
    lens[heap[heap_max]] = 0;
    for h in heap_max + 1..HEAP_SIZE {
        let n = heap[h];
        let mut bits = lens[dad[n]] as usize + 1;
        if bits > max_length {
            bits = max_length;
            overflow += 1;
        }
        lens[n] = bits as u8;
        if n > max_code {
            continue;
        }
        bl_count[bits] += 1;
        let xbits = if n >= base { extra[n - base] as i64 } else { 0 };
        let f = freq[n] as i64;
        cost.opt += f * (bits as i64 + xbits);
        if let Some(s) = stree {
            cost.fixed += f * (s[n] as i64 + xbits);
        }
    }
    if overflow > 0 {
        while overflow > 0 {
            let mut bits = max_length - 1;
            while bl_count[bits] == 0 {
                bits -= 1;
            }
            bl_count[bits] -= 1;
            bl_count[bits + 1] += 2;
            bl_count[max_length] -= 1;
            overflow -= 2;
        }
        let mut h = HEAP_SIZE;
        for bits in (1..=max_length).rev() {
            let mut n = bl_count[bits];
            while n != 0 {
                h -= 1;
                let m = heap[h];
                if m > max_code {
                    continue;
                }
                if lens[m] as usize != bits {
                    cost.opt += (bits as i64 - lens[m] as i64) * freq[m] as i64;
                    lens[m] = bits as u8;
                }
                n -= 1;
            }
        }
    }
    lens.truncate(max_code + 1);
    Tree { lens, max_code }
}

/// Code de repetition d'une liste de longueurs : (symbole, valeur, bits).
///
/// `scan_tree` et `send_tree` de `trees.c` parcourent la liste de la meme facon ;
/// les litteraux et les distances sont parcourus **separement**.
fn run_lengths(lens: &[u8]) -> Vec<(usize, u32, u8)> {
    let mut out = Vec::new();
    let limits = |next: i32, same: bool| match (next, same) {
        (0, _) => (138, 3),
        (_, true) => (6, 3),
        _ => (7, 4),
    };
    let mut prev = -1i32;
    let mut next = lens[0] as i32;
    let mut count = 0;
    let (mut max_count, mut min_count) = limits(next, false);
    for n in 0..lens.len() {
        let cur = next;
        // La sentinelle de fin ne vaut aucune longueur reelle.
        next = lens.get(n + 1).map_or(0xffff, |&l| l as i32);
        count += 1;
        if count < max_count && cur == next {
            continue;
        }
        if count < min_count {
            for _ in 0..count {
                out.push((cur as usize, 0, 0));
            }
        } else if cur != 0 {
            if cur != prev {
                out.push((cur as usize, 0, 0));
                count -= 1;
            }
            out.push((REP_3_6, count as u32 - 3, 2));
        } else if count <= 10 {
            out.push((REPZ_3_10, count as u32 - 3, 3));
        } else {
            out.push((REPZ_11_138, count as u32 - 11, 7));
        }
        count = 0;
        prev = cur;
        (max_count, min_count) = limits(next, cur == next);
    }
    out
}

/// Un symbole en attente : litteral (`dist == 0`) ou copie.
#[derive(Clone, Copy)]
struct Sym {
    dist: u16,
    lit_or_len: u16,
}

/// Symboles du bloc courant et ecriture des blocs (`trees.c`).
struct Blocks<'a> {
    data: &'a [u8],
    w: BitWriter,
    syms: Vec<Sym>,
    lfreq: [u32; L_CODES],
    dfreq: [u32; D_CODES],
    block_start: usize,
}

impl<'a> Blocks<'a> {
    fn new(data: &'a [u8]) -> Self {
        let mut b = Blocks {
            data,
            w: BitWriter::default(),
            syms: Vec::with_capacity(SYM_END),
            lfreq: [0; L_CODES],
            dfreq: [0; D_CODES],
            block_start: 0,
        };
        b.lfreq[END_BLOCK] = 1;
        b
    }

    /// Enregistre un litteral ; rend `true` quand le bloc est plein.
    fn literal(&mut self, byte: u8) -> bool {
        self.syms.push(Sym {
            dist: 0,
            lit_or_len: byte as u16,
        });
        self.lfreq[byte as usize] += 1;
        self.syms.len() == SYM_END
    }

    /// Enregistre une copie ; rend `true` quand le bloc est plein.
    fn copy(&mut self, dist: usize, len: usize) -> bool {
        self.syms.push(Sym {
            dist: dist as u16,
            lit_or_len: len as u16,
        });
        self.lfreq[END_BLOCK + 1 + length_code(len)] += 1;
        self.dfreq[dist_code(dist)] += 1;
        self.syms.len() == SYM_END
    }

    /// Ferme le bloc a la position `end` : non compresse, arbres fixes ou arbres
    /// propres, au plus court (`_tr_flush_block`).
    fn flush(&mut self, end: usize, last: bool) {
        let fixed_l = static_ltree_lens();
        let fixed_d = vec![5u8; D_CODES];
        let mut cost = Cost::default();
        let l = build_tree(&self.lfreq, &EXTRA_L, 257, 15, Some(&fixed_l), &mut cost);
        let d = build_tree(&self.dfreq, &EXTRA_D, 0, 15, Some(&fixed_d), &mut cost);
        let runs_l = run_lengths(&l.lens);
        let runs_d = run_lengths(&d.lens);
        let mut blfreq = [0u32; BL_CODES];
        for &(s, _, _) in runs_l.iter().chain(&runs_d) {
            blfreq[s] += 1;
        }
        let bl = build_tree(&blfreq, &EXTRA_BL, 0, 7, None, &mut cost);
        let bl_len = |s: usize| bl.lens.get(s).copied().unwrap_or(0);
        let max_blindex = (3..BL_CODES)
            .rev()
            .find(|&r| bl_len(BL_ORDER[r]) != 0)
            .unwrap_or(2);
        cost.opt += 3 * (max_blindex as i64 + 1) + 5 + 5 + 4;

        let fixed_bytes = (cost.fixed + 3 + 7) >> 3;
        let opt_bytes = ((cost.opt + 3 + 7) >> 3).min(fixed_bytes);
        let stored = end - self.block_start;
        let last_bit = last as u32;
        if stored as i64 + 4 <= opt_bytes {
            self.w.send(last_bit, 3);
            self.w.windup();
            let n = stored as u16;
            self.w.out.extend_from_slice(&n.to_le_bytes());
            self.w.out.extend_from_slice(&(!n).to_le_bytes());
            self.w
                .out
                .extend_from_slice(&self.data[self.block_start..end]);
        } else if fixed_bytes == opt_bytes {
            self.w.send((1 << 1) + last_bit, 3);
            let codes_l = gen_codes(&fixed_l);
            let codes_d: Vec<u32> = (0..D_CODES as u32).map(|n| bi_reverse(n, 5)).collect();
            self.write_symbols(&codes_l, &fixed_l, &codes_d, &fixed_d);
        } else {
            self.w.send((2 << 1) + last_bit, 3);
            self.w.send((l.max_code + 1 - 257) as u32, 5);
            self.w.send(d.max_code as u32, 5);
            self.w.send((max_blindex + 1 - 4) as u32, 4);
            for &s in &BL_ORDER[..=max_blindex] {
                self.w.send(bl_len(s) as u32, 3);
            }
            let bl_codes = gen_codes(&bl.lens);
            for &(s, value, bits) in runs_l.iter().chain(&runs_d) {
                self.w.send(bl_codes[s], bl.lens[s]);
                self.w.send(value, bits);
            }
            self.write_symbols(&gen_codes(&l.lens), &l.lens, &gen_codes(&d.lens), &d.lens);
        }

        self.syms.clear();
        self.lfreq = [0; L_CODES];
        self.dfreq = [0; D_CODES];
        self.lfreq[END_BLOCK] = 1;
        self.block_start = end;
        if last {
            self.w.windup();
        }
    }

    fn write_symbols(&mut self, lcodes: &[u32], llens: &[u8], dcodes: &[u32], dlens: &[u8]) {
        for s in &self.syms {
            let v = s.lit_or_len as usize;
            if s.dist == 0 {
                self.w.send(lcodes[v], llens[v]);
                continue;
            }
            let lc = length_code(v);
            self.w
                .send(lcodes[lc + END_BLOCK + 1], llens[lc + END_BLOCK + 1]);
            self.w.send((v - BASE_L[lc] as usize) as u32, EXTRA_L[lc]);
            let dc = dist_code(s.dist as usize);
            self.w.send(dcodes[dc], dlens[dc]);
            self.w.send((s.dist - BASE_D[dc]) as u32, EXTRA_D[dc]);
        }
        self.w.send(lcodes[END_BLOCK], llens[END_BLOCK]);
    }
}

/// Recherche des copies : chaines de hachage de `deflate.c`.
///
/// Les positions sont absolues. La position 0 sert de fin de chaine, comme dans
/// zlib : une copie n'est donc jamais prise au premier octet.
struct Matcher<'a> {
    data: &'a [u8],
    head: Vec<u32>,
    prev: Vec<u32>,
    cfg: Config,
    match_start: usize,
}

impl<'a> Matcher<'a> {
    /// Range la position `pos` et rend la derniere position de meme hachage.
    fn insert(&mut self, pos: usize) -> usize {
        let d = &self.data[pos..pos + MIN_MATCH];
        let h =
            (((d[0] as usize) << 10) ^ ((d[1] as usize) << 5) ^ d[2] as usize) & (HASH_SIZE - 1);
        let before = self.head[h];
        self.prev[pos & (W_SIZE - 1)] = before;
        self.head[h] = pos as u32;
        before as usize
    }

    /// Plus longue copie pour `pos` meilleure que `prev_length` (`longest_match`).
    fn longest(&mut self, pos: usize, mut cand: usize, prev_length: usize) -> usize {
        let scan = &self.data[pos..];
        let lookahead = scan.len();
        let mut chain = self.cfg.chain;
        if prev_length >= self.cfg.good {
            chain >>= 2;
        }
        let nice = self.cfg.nice.min(lookahead);
        let limit = pos.saturating_sub(MAX_DIST);
        let reach = lookahead.min(MAX_MATCH);
        let mut best = prev_length;
        loop {
            let m = &self.data[cand..];
            // Une copie plus longue porte forcement les octets `best - 1` et `best`.
            if best < lookahead
                && m[best] == scan[best]
                && m[best - 1] == scan[best - 1]
                && m[0] == scan[0]
                && m[1] == scan[1]
            {
                let len = (0..reach).take_while(|&k| m[k] == scan[k]).count();
                if len > best {
                    self.match_start = cand;
                    best = len;
                    if len >= nice {
                        break;
                    }
                }
            }
            cand = self.prev[cand & (W_SIZE - 1)] as usize;
            chain -= 1;
            if cand <= limit || chain == 0 {
                break;
            }
        }
        best.min(lookahead)
    }
}

/// Niveaux 1 a 3 : la premiere copie trouvee est prise.
fn deflate_fast(m: &mut Matcher, b: &mut Blocks) {
    let data = m.data;
    let n = data.len();
    let mut pos = 0;
    while pos < n {
        let mut len = 0;
        if n - pos >= MIN_MATCH {
            let head = m.insert(pos);
            if head != 0 && pos - head <= MAX_DIST {
                len = m.longest(pos, head, MIN_MATCH - 1);
            }
        }
        let full = if len >= MIN_MATCH {
            let full = b.copy(pos - m.match_start, len);
            let end = pos + len;
            // Une copie longue n'est pas indexee : c'est le prix de la vitesse.
            if len <= m.cfg.lazy && n - end >= MIN_MATCH {
                for p in pos + 1..end {
                    m.insert(p);
                }
            }
            pos = end;
            full
        } else {
            pos += 1;
            b.literal(data[pos - 1])
        };
        if full {
            b.flush(pos, false);
        }
    }
    b.flush(n, true);
}

/// Niveaux 4 a 9 : une copie n'est prise que si la position suivante n'en donne
/// pas une plus longue.
fn deflate_slow(m: &mut Matcher, b: &mut Blocks) {
    let data = m.data;
    let n = data.len();
    let mut pos = 0;
    let mut len = MIN_MATCH - 1;
    let mut pending = false;
    while pos < n {
        let mut head = 0;
        if n - pos >= MIN_MATCH {
            head = m.insert(pos);
        }
        let prev_len = len;
        let prev_match = m.match_start;
        len = MIN_MATCH - 1;
        if head != 0 && prev_len < m.cfg.lazy && pos - head <= MAX_DIST {
            len = m.longest(pos, head, prev_len);
            if len == MIN_MATCH && pos - m.match_start > TOO_FAR {
                len = MIN_MATCH - 1;
            }
        }
        if prev_len >= MIN_MATCH && len <= prev_len {
            let full = b.copy(pos - 1 - prev_match, prev_len);
            let end = pos - 1 + prev_len;
            for p in pos + 1..end {
                if p + MIN_MATCH <= n {
                    m.insert(p);
                }
            }
            pending = false;
            len = MIN_MATCH - 1;
            pos = end;
            if full {
                b.flush(pos, false);
            }
        } else {
            if pending && b.literal(data[pos - 1]) {
                b.flush(pos, false);
            }
            pending = true;
            pos += 1;
        }
    }
    if pending {
        b.literal(data[n - 1]);
    }
    b.flush(n, true);
}

/// Somme de controle Adler-32, celle de `zlib.adler32(data)`.
pub fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for chunk in data.chunks(5552) {
        for &x in chunk {
            a += x as u32;
            b += a;
        }
        a %= 65521;
        b %= 65521;
    }
    (b << 16) | a
}

/// `zlib.compress(data, level)` : memes octets que zlib 1.3.1.
///
/// `level` va de 1 a 9 ; `-1` est le defaut de Python et vaut 6.
///
/// # Panics
///
/// Pour tout autre niveau, 0 compris (voir la documentation du module).
pub fn compress(data: &[u8], level: i32) -> Vec<u8> {
    let level = if level == -1 { 6 } else { level };
    assert!(
        (1..=9).contains(&level),
        "niveau {level} non porte : 1 a 9, ou -1"
    );
    let flags = match level {
        1 => 0,
        2..=5 => 1,
        6 => 2,
        _ => 3,
    };
    let mut header = 0x7800u32 | (flags << 6);
    header += 31 - header % 31;

    let mut b = Blocks::new(data);
    b.w.out.extend_from_slice(&(header as u16).to_be_bytes());
    let mut m = Matcher {
        data,
        head: vec![0; HASH_SIZE],
        prev: vec![0; W_SIZE],
        cfg: config(level),
        match_start: 0,
    };
    if level <= 3 {
        deflate_fast(&mut m, &mut b);
    } else {
        deflate_slow(&mut m, &mut b);
    }
    let mut out = b.w.out;
    out.extend_from_slice(&adler32(data).to_be_bytes());
    out
}

/// Lecture bit a bit d'un flux DEFLATE.
struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl BitReader<'_> {
    fn bits(&mut self, n: u8) -> Result<usize, String> {
        let mut v = 0;
        for k in 0..n {
            let byte = self.data.get(self.pos >> 3).ok_or("flux tronque")?;
            v |= ((byte >> (self.pos & 7)) as usize & 1) << k;
            self.pos += 1;
        }
        Ok(v)
    }

    /// Lit un symbole en descendant l'arbre canonique, longueur par longueur.
    fn symbol(&mut self, tree: &Decoder) -> Result<usize, String> {
        let (mut code, mut first, mut index) = (0usize, 0usize, 0usize);
        for &count in &tree.count[1..] {
            code |= self.bits(1)?;
            if code < first + count {
                return Ok(tree.order[index + code - first]);
            }
            index += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err("code de Huffman invalide".to_string())
    }
}

/// Arbre canonique a lire : nombre de codes par longueur, symboles dans l'ordre.
struct Decoder {
    count: [usize; 16],
    order: Vec<usize>,
}

impl Decoder {
    fn new(lens: &[u8]) -> Decoder {
        let mut count = [0usize; 16];
        for &l in lens {
            count[l as usize] += 1;
        }
        let mut order: Vec<usize> = (0..lens.len()).filter(|&s| lens[s] > 0).collect();
        order.sort_by_key(|&s| (lens[s], s));
        Decoder { count, order }
    }
}

/// `zlib.decompress(stream)` : lit un flux zlib, controle Adler-32 compris.
///
/// Decodeur direct et lent, suffisant pour verifier un aller-retour.
pub fn decompress(stream: &[u8]) -> Result<Vec<u8>, String> {
    if stream.len() < 6 {
        return Err("flux tronque".to_string());
    }
    let header = u16::from_be_bytes([stream[0], stream[1]]);
    if stream[0] & 0x0f != 8 || header % 31 != 0 || stream[1] & 0x20 != 0 {
        return Err("en-tete zlib invalide".to_string());
    }
    let mut r = BitReader {
        data: stream,
        pos: 16,
    };
    let mut out: Vec<u8> = Vec::new();
    loop {
        let last = r.bits(1)? == 1;
        let (ltree, dtree) = match r.bits(2)? {
            0 => {
                let at = (r.pos + 7) >> 3;
                let head = stream.get(at..at + 4).ok_or("flux tronque")?;
                let n = u16::from_le_bytes([head[0], head[1]]);
                if n != !u16::from_le_bytes([head[2], head[3]]) {
                    return Err("longueur de bloc invalide".to_string());
                }
                let end = at + 4 + n as usize;
                out.extend_from_slice(stream.get(at + 4..end).ok_or("flux tronque")?);
                r.pos = end * 8;
                if last {
                    break;
                }
                continue;
            }
            1 => (
                Decoder::new(&static_ltree_lens()),
                Decoder::new(&[5u8; D_CODES]),
            ),
            2 => {
                let hlit = r.bits(5)? + 257;
                let hdist = r.bits(5)? + 1;
                let hclen = r.bits(4)? + 4;
                let mut bl = [0u8; BL_CODES];
                for &s in &BL_ORDER[..hclen] {
                    bl[s] = r.bits(3)? as u8;
                }
                let bl = Decoder::new(&bl);
                let mut lens: Vec<u8> = Vec::new();
                while lens.len() < hlit + hdist {
                    let (value, times) = match r.symbol(&bl)? {
                        REP_3_6 => (
                            *lens.last().ok_or("repetition sans precedent")?,
                            3 + r.bits(2)?,
                        ),
                        REPZ_3_10 => (0, 3 + r.bits(3)?),
                        REPZ_11_138 => (0, 11 + r.bits(7)?),
                        s => (s as u8, 1),
                    };
                    lens.extend(std::iter::repeat(value).take(times));
                }
                if lens.len() != hlit + hdist {
                    return Err("longueurs de codes en trop".to_string());
                }
                let d = lens.split_off(hlit);
                (Decoder::new(&lens), Decoder::new(&d))
            }
            _ => return Err("type de bloc invalide".to_string()),
        };
        loop {
            let s = r.symbol(&ltree)?;
            if s < END_BLOCK {
                out.push(s as u8);
                continue;
            }
            if s == END_BLOCK {
                break;
            }
            let lc = s - END_BLOCK - 1;
            let len = *BASE_L.get(lc).ok_or("longueur invalide")? as usize + r.bits(EXTRA_L[lc])?;
            let dc = r.symbol(&dtree)?;
            let dist =
                *BASE_D.get(dc).ok_or("distance invalide")? as usize + r.bits(EXTRA_D[dc])?;
            let from = out.len().checked_sub(dist).ok_or("distance trop grande")?;
            for k in 0..len {
                out.push(out[from + k]);
            }
        }
        if last {
            break;
        }
    }
    let at = (r.pos + 7) >> 3;
    let sum = stream.get(at..at + 4).ok_or("flux tronque")?;
    if u32::from_be_bytes([sum[0], sum[1], sum[2], sum[3]]) != adler32(&out) {
        return Err("somme de controle Adler-32 differente".to_string());
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256::sha256_hex;

    /// Generateur congruentiel lineaire : les memes donnees se refont en Python.
    fn lcg(seed: u32) -> impl FnMut() -> u32 {
        let mut x = seed;
        move || {
            x = x.wrapping_mul(1103515245).wrapping_add(12345) & 0x7fff_ffff;
            x >> 16
        }
    }

    fn noise(seed: u32, n: usize) -> Vec<u8> {
        let mut g = lcg(seed);
        (0..n).map(|_| g() as u8).collect()
    }

    /// Frequences de Fibonacci, melangees : un arbre tres desequilibre.
    fn fibonacci(m: u8) -> Vec<u8> {
        let (mut a, mut b) = (1usize, 1usize);
        let mut out = Vec::new();
        for s in 0..m {
            out.extend(std::iter::repeat(s).take(a));
            (a, b) = (b, a + b);
        }
        let mut g = lcg(5);
        for i in (1..out.len()).rev() {
            out.swap(i, g() as usize % (i + 1));
        }
        out
    }

    /// Un octet, du bruit sur 64 valeurs, puis les `len` premiers octets du bruit.
    fn echo(dist: usize, len: usize, tail: &[u8]) -> Vec<u8> {
        let n: Vec<u8> = noise(9, dist).iter().map(|x| x & 63).collect();
        [b"x", &n[..], &n[..len], tail].concat()
    }

    fn data(name: &str) -> Vec<u8> {
        match name {
            "vide" => Vec::new(),
            "un octet" => b"a".to_vec(),
            "motif" => b"ab".repeat(8),
            "phrase" => b"Je compresse, tu compresses, il compresse. ".repeat(3),
            "zeros" => vec![0; 70_000],
            "bruit" => noise(1, 40_000),
            // Bloc non compresse et arbre fixe a un octet pres.
            "quarante octets" => noise(1, 40),
            // L'arbre des longueurs depasse 7 bits et doit etre replie.
            "bruit modulo 200" => noise(1, 1600).iter().map(|x| x % 200).collect(),
            "binaire" => {
                let mut g = lcg(2);
                (0..60_000).map(|_| 48 + ((g() >> 3) & 1) as u8).collect()
            }
            "fibonacci" => fibonacci(18),
            "echo a 32506" => echo(32506, 40, b""),
            "echo a 32507" => echo(32507, 40, b""),
            "trois octets a 4096" => echo(4096, 3, b".."),
            _ => echo(4097, 3, b".."),
        }
    }

    /// Longueurs aux niveaux 1 a 9 et empreinte des neuf flux mis bout a bout,
    /// releves avec `zlib.compress` de Python 3.12 (zlib 1.3.1).
    #[test]
    fn memes_octets_que_zlib() {
        let expected: [(&str, [usize; 9], &str); 14] = [
            ("vide", [8, 8, 8, 8, 8, 8, 8, 8, 8], "0afa128d49fd4f05"),
            ("un octet", [9, 9, 9, 9, 9, 9, 9, 9, 9], "65bfebecb404000c"),
            (
                "motif",
                [12, 12, 12, 12, 12, 12, 12, 12, 12],
                "b0abda45cb37d42d",
            ),
            (
                "phrase",
                [38, 38, 38, 38, 38, 38, 38, 38, 38],
                "41625ac98f1663af",
            ),
            (
                "zeros",
                [329, 329, 329, 91, 91, 91, 91, 91, 91],
                "dbbdcc39c90f08c9",
            ),
            (
                "bruit",
                [
                    40021, 40021, 40021, 40021, 40021, 40021, 40021, 40021, 40021,
                ],
                "73dba4e75c1fa721",
            ),
            (
                "quarante octets",
                [51, 51, 51, 51, 51, 51, 51, 51, 51],
                "a54a2f1cde205227",
            ),
            (
                "bruit modulo 200",
                [1573, 1573, 1573, 1573, 1573, 1573, 1573, 1573, 1573],
                "7a5f88ce28a5ac15",
            ),
            (
                "binaire",
                [13411, 12473, 12146, 10345, 10059, 9610, 9471, 9395, 9478],
                "bbcbc48c50815ea8",
            ),
            (
                "fibonacci",
                [2927, 2874, 2832, 2787, 2753, 2741, 2740, 2741, 2741],
                "e2cd3e01732c9178",
            ),
            (
                "echo a 32506",
                [
                    24949, 24949, 24949, 24612, 24612, 24612, 24612, 24612, 24612,
                ],
                "04856cbf1e9851d7",
            ),
            (
                "echo a 32507",
                [
                    24972, 24972, 24972, 24634, 24634, 24634, 24634, 24634, 24634,
                ],
                "101f8fd8f973af8b",
            ),
            (
                "trois octets a 4096",
                [3119, 3119, 3119, 3119, 3119, 3119, 3119, 3119, 3119],
                "7648ee2c059f44e9",
            ),
            (
                "trois octets a 4097",
                [3121, 3121, 3121, 3120, 3120, 3120, 3120, 3120, 3120],
                "ea7bae765ec20b52",
            ),
        ];
        for (name, lens, digest) in expected {
            let d = data(name);
            let streams: Vec<Vec<u8>> = (1..=9).map(|l| compress(&d, l)).collect();
            let got: Vec<usize> = streams.iter().map(Vec::len).collect();
            assert_eq!(got, lens, "{name}");
            assert_eq!(&sha256_hex(&streams.concat())[..16], digest, "{name}");
            for s in &streams {
                assert_eq!(decompress(s).unwrap(), d, "{name}");
            }
        }
    }

    #[test]
    fn flux_connus() {
        assert_eq!(compress(b"", 6), [0x78, 0x9c, 3, 0, 0, 0, 0, 1]);
        assert_eq!(compress(b"abc", -1), compress(b"abc", 6));
        assert_eq!(adler32(&noise(1, 40_000)), 1_643_323_017);
    }

    #[test]
    fn flux_abimes_refuses() {
        let mut s = compress(b"Je compresse, tu compresses.", 9);
        assert!(decompress(&s[..s.len() - 1]).is_err());
        assert!(decompress(&s[..3]).is_err());
        *s.last_mut().unwrap() ^= 1;
        assert_eq!(
            decompress(&s).unwrap_err(),
            "somme de controle Adler-32 differente"
        );
        assert!(decompress(b"pas un flux zlib").is_err());
    }

    #[test]
    #[should_panic(expected = "niveau 0 non porte")]
    fn niveau_zero_refuse() {
        compress(b"abc", 0);
    }
}
