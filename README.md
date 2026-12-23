# Odd Symmetric Powers over CM Fields Proved Potentially Automorphic in Arbitrary Weight

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/YFOHV.PTOQF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568593  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25322319  
**Hexagon:** https://hexagonmath.org/2612.04112  

## Summary

Let F be any CM number field. We prove potential automorphy of all symmetric powers, odd as well as even, of every non-dihedral regular algebraic cuspidal representation of GL(2) over F. Matsumoto obtained the even powers in arbitrary weight and all powers under a parallel determinant-weight hypothesis. We obtain odd powers also when the weight gaps have mixed parity. We impose no conjugate self-duality. The transfers are cuspidal and match the full local parameters, including monodromy, at every place. For any finite list of forms and powers and any bound on the number of rational primes below relative ramification, one totally real field B of odd degree over the rationals suffices. The transfers exist over YB for every CM extension Y of F satisfying the bound, with no restriction on degree or Galois group, and persist up all further cyclic towers. A single tower of odd degrees with finite local degrees everywhere works eventually for every CM field, form and power. We prove joint Sato–Tate for projectively independent pairs in every Frobenius class of a finite Galois CM extension, allowing nonconstant determinants, and completed Rankin–Selberg functional equations for pairs of symmetric powers over the original field. The odd powers give a proof of the single-form Sato–Tate law including the mixed-parity case, beyond the parallel determinant-weight setting of Matsumoto's distribution remark. We give an independent proof of Matsumoto's theorem on the Ramanujan conjecture at every finite place. The construction uses two different involutions to pair the residual representations and the local crystalline components of a single induction.

## Repository Contents

- `paper/symmetric_powers_cm_joint_sato_tate_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/symmetric_powers_cm_joint_sato_tate_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 36 of 37 checked statements are proved unconditionally (same-parity twist arithmetic in Section 1.3, weight-tiling and reflection bookkeeping in Section 2.2, conjugate-orbit, alternating-form, twelfth-power, and normal-order steps in Section 3, permutation-sign steps of Lemma 4.2 and Legendre-curve and matrix-commutator calculations in Section 4.2, Sylow index, core, clean-block, and tower-cut steps in Section 5, string-lift, index-congruence, parabolic-criterion, dominance, and saturation steps in Section 6 and Lemma 6.4, symmetric-power determinant and tempered multiset recovery in Section 7, and class-law uniqueness, convergence, Sato–Tate moments, and sign parity in Section 8.2), and 1 (the spherical Ramanujan power bound of Section 7.1 for Theorem C) is proved from the symmetric-power bounds supplied by Proposition 6.1, Varma, 2024 Theorem 1, and Jacquet and Shalika, 1981 Part I Corollary 2.5, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A–D, Propositions 4.1, 5.1, 6.1, and 6.3, Lemmas 2.1 and 6.2, p-adic Hodge–Tate identification, Clozel's purity relations, Tadic's unitary center bound, automorphy lifting, patching, Galois representations, and automorphic L-functions are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:36:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
