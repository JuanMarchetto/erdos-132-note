# On distances of low multiplicity: the cases 7 ≤ n ≤ 13 of a problem of Erdős

Supporting material (paper + verification code) for the note of the same title.
Erdős Problem [#132](https://www.erdosproblems.com/132).

**Result.** For every `n` with `7 ≤ n ≤ 13`, every set of `n` points in the plane has at
least two distances that each occur at least once but at most `n` times. The cases
`n = 7, 8, 9, 10, 13` are unconditional; `n = 11` and `n = 12` rest on Wei's classification
of 11-point 5-distance sets [Wei, *Ars Combin.* **102** (2011), 505–515], whose
triangular-lattice part is re-derived independently here.

> This is a finite result on small cases. It does **not** resolve Erdős #132 for general `n`,
> which remains open.

## Contents

- `paper/` — the note (`note.pdf`) and its LaTeX source (`note.tex`, `refs.bib`, `note.bbl`).
- `tools/` — Python scripts (stdlib only) that verify the multiplicity profiles for
  `n = 8, 9, 11, 13`, the lattice enumerations, and the Wei 2012 figure comparison; plus the
  exact classification data (`*.json`).
- `rust/` — exact-arithmetic engines (no floating point on any decision path):
  - `fewdist/` (with `covering/`, `distgeom/`): the descent-and-extension certifier.
    - n=10 (unconditional, via the Erdős–Fishburn classification of `E₉(4)`):
      `cargo run -p fewdist --release --bin e12_descent -- --n10`  → 0 survivors.
    - n=12, k=6 (one-point extension over the regular 11-gon `R₁₁`):
      `cargo run -p fewdist --release --bin e12_descent -- --r11`  → 0 survivors.
  - `wei-xcheck/` (standalone, zero dependencies): independent exhaustive re-derivation of
    the triangular-lattice classes of `E₁₁(5)`.
    `cd rust/wei-xcheck && cargo run --release`  → 3 classes.

## Reproducing

- Rust (edition 2021), `cargo build --release` inside `rust/` (the workspace is
  `covering` + `distgeom` + `fewdist`; `wei-xcheck` is a separate crate).
- Python 3, standard library only, for `tools/`.

## AI assistance

The proofs, the exact-arithmetic computations (this code), and the exposition of the note
were developed with substantial assistance from Anthropic's Claude language models. The
author directed the work, verified the results, and is solely responsible for any remaining
errors.

## License

Code: MIT (see `LICENSE`). The note in `paper/` is © the author.
