//! Imprime la lista determinista de tareas de la campaña hunt4
//! (mismo generador y mismo orden), para mapear tasks_done → cobertura.
//! Uso: listtasks4 [--umax P] [--qmax P]

use covering::hunt::{
    dyadic_prime_tuples, family_bad_triple_plus_one, family_semiprime_quartets, Candidate,
};
use std::collections::BTreeSet;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut u_max = 37u64;
    let mut q_max = 17u64;
    let mut i = 1;
    while i + 1 < args.len() {
        match args[i].as_str() {
            "--umax" => u_max = args[i + 1].parse().unwrap(),
            "--qmax" => q_max = args[i + 1].parse().unwrap(),
            other => panic!("flag desconocida: {other}"),
        }
        i += 2;
    }
    let mut tasks: Vec<Candidate> = Vec::new();
    for t in dyadic_prime_tuples(3, 7, u_max) {
        tasks.extend(family_semiprime_quartets(&t));
        tasks.extend(family_bad_triple_plus_one(t[0], t[1], t[2]));
    }
    for q in dyadic_prime_tuples(4, 11, q_max) {
        tasks.extend(family_semiprime_quartets(&q));
    }
    let mut seen: BTreeSet<Vec<u64>> = BTreeSet::new();
    tasks.retain(|c| seen.insert(c.a.clone()));
    tasks.sort_by_key(|c| (*c.a.iter().max().unwrap(), c.a.clone()));
    for (i, c) in tasks.iter().enumerate() {
        println!(
            "{i}\t{}\t{}\t{:?}\t{:?}",
            c.a.iter().max().unwrap(),
            c.family,
            c.a,
            c.primes
        );
    }
}
