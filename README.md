# Odd Symmetric Powers over CM Fields Proved Potentially Automorphic in Arbitrary Weight

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Odd Symmetric Powers over CM Fields Proved Potentially Automorphic in Arbitrary Weight*.

## Summary

Over any CM number field `F`, we prove potential automorphy of all symmetric powers — odd as well as even, including mixed-parity weight gaps and without conjugate self-duality — of every non-dihedral regular algebraic cuspidal representation of `GL(2)` over `F`, matching full local parameters including monodromy at every place. A single totally real odd-degree tower works eventually for every CM field, form, and power. We establish joint Sato–Tate for projectively independent pairs in every Frobenius class of a finite Galois CM extension (allowing nonconstant determinants), completed Rankin–Selberg functional equations over `F`, the single-form Sato–Tate law including mixed-parity weights, and an independent proof of Matsumoto's theorem on the Ramanujan conjecture at every finite place.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/symmetric_powers_cm_joint_sato_tate_v1.pdf` | Frozen `v1` manuscript PDF (29 pages) |
| `paper/symmetric_powers_cm_joint_sato_tate.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`SymPowCM`, `36` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `37` mapped declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`36` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `37` mapped declarations, `0` custom axioms; Theorems A–D and automorphy/descent/patching kept in paper):** Key combinatorial, algebraic, and analytic steps are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the labelled weight tiling in Section 2.2, the deduction of the spherical Ramanujan bound in Section 7.1 (taking all-powers spherical root bounds from Proposition 6.1, `[Va]`, and `[JS]` as hypothesis), tempered parameter recovery from Weil support in Section 7.2, class-law determination on `U(2)` via character integrals in Section 8.2, and steps of Sections 1.3 and 3–6. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
