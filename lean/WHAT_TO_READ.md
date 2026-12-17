# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), explicit combinatorial, algebraic and analytic steps of the proofs in the paper: the tiling of the labelled weights that produces the full list `0, …, N − 1` at every embedding (Section 2.2), the deduction of the Ramanujan bound at a spherical place from the bounds for all symmetric powers (Section 7.1), the recovery of a tempered local parameter from its Weil support (Section 7.2), the determination of a class law on `U(2)`, and of the joint law of two classes, by the integrals of the irreducible characters (Section 8.2), and smaller steps of Sections 1.3, 3, 4, 5 and 6. Theorems A–D themselves, and the automorphy, descent, patching and local–global arguments behind them, are not formalized here.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [SymPowCM/Defs.lean](SymPowCM/Defs.lean) and the statements in [SymPowCM/Paper/Statements.lean](SymPowCM/Paper/Statements.lean). Each summary below inherits every hypothesis of its Lean theorem; the statements are the exact claims.

## Proved

Weights (Sections 1.3 and 2.2). The binary has labels `h, h + m` at `τ` and `h′, h′ + m′` at `cτ`; Clozel's relations `m′ = m` and `h + h′ + m = w` are hypotheses on these integers.

- `sec2_2_tau_half`: over the lifts `(j, b)`, `0 ≤ j < d/m`, `0 ≤ b < m`, the shift `j n m + b − a h` plus the labels `(a − i) h + i (h + m)` of `Sym^a` give `0, …, d n − 1` once each (`n = a + 1`, `m ∣ d`).
- `sec2_2_reflection`, `sec2_2_full_list`: the complementary shifts at the conjugate embeddings give the reflections in `(N − 1)/2`, so the induction has the list `0, …, N − 1` exactly once, `N = 2 d n`. `sec2_2_example`: the case `a = 2`, `d = 6`, `m = 3`.
- `sec1_3_same_parity_twist`, `sec1_3_twist_forces_parity`: when all gaps have the parity of `W`, the shifts `k_τ = (W − m_τ)/2 − h_τ` make every determinant label `W`, with `k_τ + k_{cτ} = W − w`; conversely a twist making the determinant labels equal forces one parity.

The residual pairing (Section 3): `sec3_2_omega_translates` (the exponent function of `ω` on a regular orbit changes under every nontrivial translation), `sec3_2_induced_form` (the form with zero diagonal on the two cosets is preserved by `diag(x, x⁻¹)`, and by an exchanging matrix exactly when the product of its off-diagonal entries is the sign `ε`), `sec3_2_alternating_sign`, `sec3_4_twelfth_power` (for `p > 13` the twelfth power of a generator of `(ℤ/p)ˣ` is not one), `sec3_5_normal_order` (a nontrivial normal subgroup of `S_h`, `h ≥ 5`, has order at least `|A_h|`).

Section 4: `lem4_2_even_copies`, `lem4_2_quadratic_copies` (signs of copies of a regular action); for the Legendre curve `y² = x(x − 1)(x − λ)`, `sec4_2_legendre_invariants` (`Δ = 16 λ² (λ − 1)²`, `c₄ = 16 (λ² − λ + 1)`), `sec4_2_legendre_valuations` (valuation two and a unit at an odd prime where `λ` has valuation one), `sec4_2_minus_one_square`, `sec4_2_trace_zero` (for `z ≡ 3 mod 4` and `λ ≡ −1`, exactly `z` affine points over `𝔽_z`), `sec4_2_commutator` (`[u(x), diag(1, −1)] = u(2x)` on both root groups).

Section 5: `sec5_2_sylow_index_odd`, `sec5_2_sylow_core` (a Sylow 2-subgroup of `S_h` has odd index and, for `h ≥ 5`, trivial core), `sec5_3_tower_cut` (`(Y ∩ X J) J = X J` for intermediate fields of a finite Galois extension, `Y` Galois, `X ⊆ Y J`), `sec5_3_clean_block` (one of `b + 1` disjoint blocks avoids a set of at most `b` primes).

Section 6: `sec6_2_string_relations` (the diagonal Frobenius `A` and the Jordan logarithm `T` of a special string satisfy `A T = s² T A`, with `Q = s²`, and the entries at positions `i` and `j − 1 − i` multiply to `c²`), `lem6_4_index_unit` (for `Q ≡ 1 mod p` and `j < p`, the product `∏_{i=1}^{j} (1 + Q + ⋯ + Q^{i−1})` is congruent to `j!` and prime to `p`), `lem6_4_index_formula` (the order of `GL_j(𝔽_Q)` is `(Q − 1)^j Q^{j(j−1)/2}` times that product), `sec6_6_parabolic_criterion` (an intersection matrix with entries at most one, prescribed row sums and columns `(j, 1, …, 1)` exists exactly when `j` is at most the number of rows), `sec6_6_dominance_parts`, `sec6_6_saturation`.

Section 7: `sec7_1_sym_det` (`∏_{i ≤ a} α^{a−i} β^i = (α β)^{a(a+1)/2}`), `thmC_power_bound` (see below), `sec7_2_tempered_recovery` (a multiset of strings, each a Weil type, a length and a center strictly between `−1/2` and `1/2`, whose Weil support equals that of a multiset of centered strings, is that multiset; exponents are recorded doubled).

Section 8.2: `sec8_2_class_law_unique` (a finite measure on the eigenvalue torus of `U(2)`, invariant under exchanging the eigenvalues, is determined by the integrals of `det^l · tr Sym^a`, `l ∈ ℤ`, `a ≥ 0`), `sec8_2_joint_class_law_unique` (the same for two classes and the products of characters), `sec8_2_class_law_convergence`, `sec8_2_joint_class_law_convergence` (swap-invariant probability laws, single or joint, converge weakly to a specified swap-invariant law when all their character integrals converge to its values, along any filter), `sec8_2_sato_tate_moments` (`∫_0^π ∑_{i ≤ a} cos((a − 2i)θ) · (2/π) sin² θ dθ` is `1` for `a = 0` and `0` for `a ≥ 1`), `sec8_2_sign_parity` (`tr Sym^a(−g) = (−1)^a tr Sym^a(g)`, also after the determinant twist).

## Taken as given

One theorem takes a hypothesis from outside the formalization. `thmC_power_bound` assumes, for Satake roots `α, β` with `|α β| = 1` and every `a ≥ 1`, some `f ≥ 1` with `|(α^{a−i} β^i)^f| ≤ q^{f/2}` for `0 ≤ i ≤ a`. This is what the paper's Proposition 6.1 (a spherical place above `v` for the symmetric power, with residue degree `f`), [Va, Theorem 1] (its roots) and [JS, Part I, Corollary (2.5)] (the bound for a unitary generic representation) supply; Proposition 6.1 is not formalized. The conclusion is `|α| = |β| = 1`.

No other row assumes a cited theorem, a computer check or an outside fact. Every Lean theorem is proved from Lean's three standard axioms with its hypotheses stated in full.

## Not formalized

Theorems A–D as stated; Propositions 4.1, 5.1, 6.1 and 6.3; Lemmas 2.1 and 6.2; the patched idempotent of Lemma 6.4; displays (2.1) and (2.2); the residual images of Section 3.3; the geometric construction in Lemma 4.2; the Dwork family and the lifting theorems of Sections 4.2–4.4; cyclic change and descent (Sections 5.1–5.2); the enumeration and tower of Section 5.3; the deformation problem of Section 6.4; the nonspherical and dihedral cases of Section 7.1; Section 8.1; the Tauberian step of Section 8.2 and the Weyl integration formula for `SU(2)`. Each is named in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- Labelled weights are integers with Clozel's relations as hypotheses; that they are the Hodge–Tate weights of the induction is not formalized.
- `thmC_power_bound` uses the non-strict bound `≤`, which is weaker than the strict bound of [JS], and allows any `q > 0`.
- A class of `U(2)` is represented by its pair of eigenvalues on the torus `Circle × Circle`; a law on classes is a measure invariant under exchanging the two eigenvalues.
- The `2 d` places of the split fibre are a regular orbit of a finite abelian group `G`; the exponent function of `ω` is `1` at the base place and `−1` at its translate by `u`.
- `sec5_3_tower_cut` is stated for intermediate fields of a finite Galois extension of the ground; the paper's fields lie in a fixed algebraic closure.
- `lem6_4_index_formula` proves the factorization of the order of `GL_j(𝔽_Q)` only; the order of the upper triangular subgroup and its identification with `[P_j : I]` are not formalized.

## How the release was checked

The release commit was checked by:

1. the command of [README.md](README.md), from an empty build folder: it builds every proof, checks the hashes of the frozen statement files, scans the sources and compares Lean's `#print axioms` report for every theorem with [AUDIT.md](AUDIT.md);
2. `lake comparator` on [../comparator](../comparator), in standard and `--paranoid` mode, with NanoDa 0.4.32 as its external kernel (the setting is in [../comparator/README.md](../comparator/README.md));
3. an independent re-check of the kernel export of every safe library declaration by lean4lean, con-leche, con-ron, NanoDa 0.4.32 and leanchecker-paranoid. Compiler helpers marked `unsafe` or `partial` are excluded by both the replay and the export; no proof depends on them.
