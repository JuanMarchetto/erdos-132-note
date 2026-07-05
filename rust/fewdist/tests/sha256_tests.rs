//! Vectores de prueba NIST FIPS 180-4 para el SHA-256 propio (V9).

use fewdist::sha256::{sha256_hex, Sha256};

#[test]
fn nist_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    // un millón de 'a' (vector NIST largo)
    let mut h = Sha256::new();
    let chunk = [b'a'; 1000];
    for _ in 0..1000 {
        h.update(&chunk);
    }
    assert_eq!(
        fewdist::sha256::hex(&h.finalize()),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn incremental_equals_oneshot() {
    let data: Vec<u8> = (0..=255u8).cycle().take(1000).collect();
    let oneshot = sha256_hex(&data);
    for split in [0usize, 1, 63, 64, 65, 500, 999, 1000] {
        let mut h = Sha256::new();
        h.update(&data[..split]);
        h.update(&data[split..]);
        assert_eq!(fewdist::sha256::hex(&h.finalize()), oneshot, "split={split}");
    }
}
