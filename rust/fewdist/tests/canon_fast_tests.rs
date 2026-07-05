//! V1 (diseño §3): doble implementación de canonicidad. La fuerza
//! bruta `n!` es el oráculo; el backtracking ("mini-nauty") debe
//! coincidir en TODOS los casos testeados.

use fewdist::canon::{
    canonical_form, canonical_form_fast, is_canonical, is_canonical_fast,
};
use fewdist::colorgraph::{num_edges, Coloring};
use fewdist::filters::geometric_filters;
use fewdist::inherit::vertex_deletion;
use fewdist::known::{e7_configs, e8_configs, e9_configs};
use fewdist::orderly::generate;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn random_coloring(rng: &mut Rng, n: usize, s: u8) -> Coloring {
    let m = num_edges(n);
    let v: Vec<u8> = (0..m).map(|_| (rng.next() % s as u64) as u8).collect();
    Coloring::from_vec(n, v)
}

#[test]
fn exhaustive_n4_s5_all_raw_colorings() {
    // TODOS los 5^6 = 15625 colorings crudos de K4
    let m = num_edges(4);
    for code in 0..5u64.pow(m as u32) {
        let mut v = vec![0u8; m];
        let mut c = code;
        for x in v.iter_mut() {
            *x = (c % 5) as u8;
            c /= 5;
        }
        let g = Coloring::from_vec(4, v);
        assert_eq!(is_canonical(&g), is_canonical_fast(&g), "{:?}", g.vec());
        assert_eq!(
            canonical_form(&g).vec(),
            canonical_form_fast(&g).vec(),
            "{:?}",
            g.vec()
        );
    }
}

#[test]
fn all_canonical_candidates_n5_agree() {
    // los 956 canónicos s=5 n=5 + sus borraduras de vértice (el caso
    // de uso E2)
    let levels = generate(5, 5, &[]);
    for g in &levels[3] {
        assert!(is_canonical_fast(g));
        assert_eq!(canonical_form_fast(g).vec(), g.vec());
        for v in 0..g.n() {
            let del = vertex_deletion(g, v);
            assert_eq!(
                canonical_form(&del).vec(),
                canonical_form_fast(&del).vec(),
                "borradura v={v} de {:?}",
                g.vec()
            );
        }
    }
}

#[test]
fn sampled_random_colorings_n5_n6_agree() {
    let mut rng = Rng(0x51CA);
    for _ in 0..400 {
        let n = 5 + (rng.next() % 2) as usize;
        let s = 2 + (rng.next() % 4) as u8;
        let g = random_coloring(&mut rng, n, s);
        assert_eq!(is_canonical(&g), is_canonical_fast(&g), "{:?}", g.vec());
        assert_eq!(
            canonical_form(&g).vec(),
            canonical_form_fast(&g).vec(),
            "{:?}",
            g.vec()
        );
    }
}

#[test]
fn sampled_candidates_n6_from_filtered_chain_agree() {
    // candidatos REALES de n=6 (cadena filtrada s=5 hasta n=5, hijos
    // canónicos muestreados de padres muestreados) — el requisito del
    // paso 2: "coinciden en todos los candidatos de n≤6 muestreados"
    let filters = geometric_filters();
    let levels = generate(5, 5, &filters);
    let mut rng = Rng(0xCA9D);
    let mut tested = 0;
    for (i, parent) in levels[3].iter().enumerate() {
        if !i.is_multiple_of(37) {
            continue; // muestreo de padres (~25 de 916)
        }
        for child in fewdist::orderly::children(parent, 5, &filters) {
            if !rng.next().is_multiple_of(11) {
                continue; // muestreo de hijos
            }
            assert!(is_canonical(&child));
            assert!(is_canonical_fast(&child));
            assert_eq!(canonical_form_fast(&child).vec(), child.vec());
            for v in 0..child.n() {
                let del = vertex_deletion(&child, v);
                assert_eq!(
                    canonical_form(&del).vec(),
                    canonical_form_fast(&del).vec()
                );
            }
            tested += 1;
        }
    }
    assert!(tested > 50, "muestreo demasiado chico: {tested}");
}

#[test]
fn known_configs_canonical_forms_agree_up_to_n8() {
    // formas canónicas de configs conocidas (n = 7, 8): fuerza bruta
    // 8! todavía tratable, y son exactamente los objetos que E2/V3
    // canonizan
    for cfg in e7_configs().iter().chain(e8_configs().iter()) {
        if cfg.coloring.n() > 8 {
            continue;
        }
        assert_eq!(
            canonical_form(&cfg.coloring).vec(),
            canonical_form_fast(&cfg.coloring).vec(),
            "{}",
            cfg.id
        );
    }
}

#[test]
#[ignore = "lento en debug: correr con cargo test --release -- --ignored"]
fn full_level_n6_is_canonical_fast_agrees() {
    // nivel 6 completo sin filtros (370438): is_canonical_fast reproduce
    // el conteo de S–Ö Table 3 generando la cadena entera con el test
    // rápido como único test de canonicidad
    use fewdist::orderly::children_with;
    let mut level = vec![Coloring::single_edge()];
    for _ in 3..=6 {
        let mut next: Vec<Coloring> = level
            .iter()
            .flat_map(|p| children_with(p, 5, &[], &is_canonical_fast))
            .collect();
        next.sort_unstable();
        level = next;
    }
    assert_eq!(level.len(), 370_438);
}

#[test]
fn canonical_forms_of_e9_deletions_agree() {
    // n=9 → borraduras n=8: exactamente el patrón E2 del nivel 9;
    // fuerza bruta 8! como oráculo (más de esto es para --ignored)
    for cfg in e9_configs() {
        let del = vertex_deletion(&cfg.coloring, 0);
        assert_eq!(
            canonical_form(&del).vec(),
            canonical_form_fast(&del).vec(),
            "{}",
            cfg.id
        );
    }
}
