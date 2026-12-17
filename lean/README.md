# Lean proofs: steps of the proofs of "Potential automorphy of all symmetric powers in arbitrary weight over CM fields and joint Sato–Tate"

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_symmetric-powers-cm-joint-sato-tate).

This folder proves in Lean 4, with Lean's mathematical library, explicit combinatorial, algebraic and analytic steps of the paper's proofs: the tiling of the labelled weights that gives the full list `0, …, N − 1` at every embedding (Section 2.2), the deduction of the Ramanujan bound at a spherical place from the bounds for all symmetric powers (Section 7.1), the recovery of a tempered local parameter from its Weil support (Section 7.2), the determination of a law on the classes of `U(2)`, and of a joint law of two classes, by the integrals of the irreducible characters, with weak convergence when these integrals converge (Section 8.2), and smaller steps of Sections 1.3 and 3–6. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full; one of them, for Section 7.1, takes as a hypothesis the root bounds that the paper's Proposition 6.1 and two cited results supply. Theorems A–D themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 37 distinct declarations across 37 mapped rows (22 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
