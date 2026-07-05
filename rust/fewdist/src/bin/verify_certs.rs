//! Re-chequeo de certificados CM persistidos (diseño §2.5: "el árbol
//! de cajas + restricción violada por caja se persiste — re-chequeo
//! más barato que la búsqueda").
//!
//! Lee un `certs/level_NN.cmcert.bin`, reconstruye el sistema CM de
//! cada candidato descartado y verifica su certificado con el
//! VERIFICADOR independiente (aritmética diádica BigInt — la pieza
//! confiable, no la búsqueda `i128`).
//!
//! ```text
//! cargo run -p fewdist --release --bin verify_certs -- \
//!     <ruta a level_NN.cmcert.bin> <n> [cm4|cm5|cm6]
//! ```

use std::process::ExitCode;

use fewdist::bnb::{verify_certificate, Certificate};
use fewdist::cm::{cm_system_with, CmStrength};
use fewdist::colorgraph::{num_edges, Coloring};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (Some(path), Some(n)) = (args.first(), args.get(1)) else {
        eprintln!("uso: verify_certs <cmcert.bin> <n> [cm4|cm5|cm6]");
        return ExitCode::FAILURE;
    };
    let n: usize = n.parse().expect("n");
    let strength = match args.get(2).map(|s| s.as_str()) {
        None | Some("cm4") => CmStrength::Cm4,
        Some("cm5") => CmStrength::Cm5,
        Some("cm6") => CmStrength::Cm6,
        Some(o) => panic!("strength inválida: {o}"),
    };
    let buf = std::fs::read(path).expect("no se pudo leer el archivo");
    if buf.len() < 16 || &buf[..8] != b"FEWDCMC1" {
        eprintln!("magic inválido");
        return ExitCode::FAILURE;
    }
    let count = u64::from_le_bytes(buf[8..16].try_into().unwrap()) as usize;
    let m = num_edges(n);
    let mut pos = 16usize;
    let mut ok = 0usize;
    let mut bad = 0usize;
    for i in 0..count {
        let veclen = u16::from_le_bytes(buf[pos..pos + 2].try_into().unwrap()) as usize;
        pos += 2;
        assert_eq!(veclen, m, "candidato {i}: largo de vec ≠ C(n,2)");
        let vec = buf[pos..pos + veclen].to_vec();
        pos += veclen;
        let certlen = u32::from_le_bytes(buf[pos..pos + 4].try_into().unwrap()) as usize;
        pos += 4;
        let cert = Certificate::from_bytes(&buf[pos..pos + certlen]).expect("cert corrupto");
        pos += certlen;
        let g = Coloring::from_vec(n, vec);
        let sys = cm_system_with(&g, strength);
        if verify_certificate(&sys, &cert) {
            ok += 1;
        } else {
            bad += 1;
            eprintln!("CERTIFICADO INVÁLIDO: candidato {i} vec={:?}", g.vec());
        }
    }
    assert_eq!(pos, buf.len(), "bytes sobrantes en el archivo");
    println!("verificados {ok}/{count} certificados; inválidos: {bad}");
    if bad > 0 {
        return ExitCode::from(2);
    }
    ExitCode::SUCCESS
}
