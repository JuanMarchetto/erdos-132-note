//! Búsqueda exhaustiva de clases de similitud de n-point k-distance sets en
//! L△, para el cierre de n=10 de Erdős #132 (colisión con Wei EJC 2012 Thm 11).
//!
//! Uso: e10_search <n> <k> <max_norm>
//! Imprime cada clase: puntos canónicos, distancias² con multiplicidades,
//! diámetro², multiplicidad del diámetro, y si contiene una copia semejante
//! de R6+ (rama del Teorema 11 de Wei).

use distgeom::lattice::{contains_r6_plus, is_chiral, search_k_distance};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        eprintln!("uso: e10_search <n> <k> <max_norm>");
        std::process::exit(2);
    }
    let n: usize = args[1].parse().expect("n entero");
    let k: usize = args[2].parse().expect("k entero");
    let max_norm: i64 = args[3].parse().expect("max_norm entero");

    let classes = search_k_distance(n, k, max_norm);
    println!(
        "# n={} k={} max_norm={} -> {} clases de similitud",
        n,
        k,
        max_norm,
        classes.len()
    );
    for (i, c) in classes.iter().enumerate() {
        let (diam, diam_mult) = *c.profile.last().expect("perfil no vacío");
        let mults: Vec<usize> = c.profile.iter().map(|&(_, m)| m).collect();
        let total: usize = mults.iter().sum();
        assert_eq!(total, n * (n - 1) / 2, "suma de multiplicidades = C(n,2)");
        println!("## clase {}", i + 1);
        println!("points: {:?}", c.points);
        println!("profile_by_sqdist: {:?}", c.profile);
        println!("mult_vector_sorted_by_sqdist: {:?}", mults);
        println!("diameter_sq: {} diameter_mult: {}", diam, diam_mult);
        println!("contains_R6plus: {}", contains_r6_plus(&c.points));
        println!("chiral: {}", is_chiral(&c.points));
    }
}
