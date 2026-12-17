-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import SymPowCM.Proofs.ClassLawConvergence
public import SymPowCM.Proofs.SatoTate
public import SymPowCM.Proofs.ClassLaws
public import SymPowCM.Proofs.Small
public import SymPowCM.Proofs.Legendre
public import SymPowCM.Proofs.Weights
public import SymPowCM.Proofs.Tower
public import SymPowCM.Proofs.Sylow
public import SymPowCM.Proofs.Recovery
public import SymPowCM.Proofs.Power
public import SymPowCM.Proofs.Index
public import SymPowCM.Proofs.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Statements

One theorem per formalized step of the paper *Potential automorphy of all symmetric powers in
arbitrary weight over CM fields and joint Sato–Tate* (Dave Goel). Each docstring names the place in
the paper. Theorems A–D themselves rest on automorphic and Galois comparison theory that is
outside this formalization; the rows below are the paper's explicit combinatorial, algebraic and
analytic steps. Where a row takes the output of a step outside Lean's library as a hypothesis,
the docstring says so.
-/

@[expose] public section

namespace SymPowCM

open MeasureTheory

/-! ## Section 1.3 and Section 2.2: the weights -/

/-- Section 1.3: with Clozel's relations `m_{cτ} = m_τ`, `h_τ + h_{cτ} + m_τ = w`, if every gap
`m_τ` has the parity of `W`, the shifts `k_τ = (W - m_τ)/2 - h_τ` are integers making every
determinant label `2 h_τ + m_τ + 2 k_τ` equal to `W`, and `k_τ + k_{cτ} = W - w`. -/
theorem sec1_3_same_parity_twist {E : Type*} (c : E → E) (h m : E → ℤ) (w W : ℤ)
    (hm : ∀ τ, m (c τ) = m τ) (hw : ∀ τ, h τ + h (c τ) + m τ = w)
    (hpar : ∀ τ, 2 ∣ W - m τ) :
    ∃ k : E → ℤ, (∀ τ, 2 * k τ = W - m τ - 2 * h τ) ∧
      (∀ τ, 2 * h τ + m τ + 2 * k τ = W) ∧ (∀ τ, k τ + k (c τ) = W - w) :=
  sec1_3_same_parity_twist_proof c h m w W hm hw hpar

/-- Section 1.3, converse: twisting changes each determinant label `2 h_τ + m_τ` by the even
integer `2 k_τ`; so if a twist makes all determinant labels equal, all gaps `m_τ` have one parity. -/
theorem sec1_3_twist_forces_parity {E : Type*} (h m k : E → ℤ) (W : ℤ)
    (hk : ∀ τ, 2 * h τ + m τ + 2 * k τ = W) : ∀ τ σ, m τ % 2 = m σ % 2 :=
  sec1_3_twist_forces_parity_proof h m k W hk

/-- Section 2.2: over the `d` lifts of `τ`, a shift plus a weight is `j n m + b + i m`, and these
give `0, …, d n - 1` once each (`n = a + 1`, `m ∣ d`). -/
theorem sec2_2_tau_half (a d m : ℕ) (h : ℤ) (hm : 0 < m) (hmd : m ∣ d) :
    tauLabels a d m h = (Multiset.range (d * (a + 1))).map fun x : ℕ => (x : ℤ) :=
  sec2_2_tau_half_proof a d m h hm hmd

/-- Section 2.2: with Clozel's relations `m' = m` and `h + h' + m = w`, the conjugate embeddings
supply the reflections of the `τ`-half in `(N - 1)/2`, `N = 2 d (a + 1)`. -/
theorem sec2_2_reflection (a d m m' : ℕ) (h h' w : ℤ) (hm' : m' = m) (hpur : h + h' + m = w) :
    conjLabels a d m m' h h' w =
      (tauLabels a d m h).map fun x => ((2 * d * (a + 1) : ℕ) : ℤ) - 1 - x :=
  sec2_2_reflection_proof a d m m' h h' w hm' hpur

/-- Section 2.2: `s` has the full list `0, …, N - 1` of labelled weights exactly once at each
embedding, `N = 2 d (a + 1)`. -/
theorem sec2_2_full_list (a d m m' : ℕ) (h h' w : ℤ) (hm : 0 < m) (hmd : m ∣ d)
    (hm' : m' = m) (hpur : h + h' + m = w) :
    inducedLabels a d m m' h h' w =
      (Multiset.range (2 * d * (a + 1))).map fun x : ℕ => (x : ℤ) :=
  sec2_2_full_list_proof a d m m' h h' w hm hmd hm' hpur

/-- Section 2.2, the example `a = 2`, `d = 6`, `m = 3`: the six shifts before subtracting `2 h`
are `0, 1, 2, 9, 10, 11`, and the three weights spaced by three over each shift give the interval
from zero to seventeen without overlaps. -/
theorem sec2_2_example :
    ((Multiset.range (6 / 3)).bind fun j => (Multiset.range 3).map fun b => j * (2 + 1) * 3 + b)
        = {0, 1, 2, 9, 10, 11} ∧
      ((Multiset.range (6 / 3)).bind fun j => (Multiset.range 3).bind fun b =>
          (Multiset.range (2 + 1)).map fun i => j * (2 + 1) * 3 + b + i * 3)
        = Multiset.range 18 :=
  sec2_2_example_proof

/-! ## Section 3: the residual pairing -/

/-- Section 3.2: the `2 d` places of the split fibre form a regular orbit of a finite abelian group
`G` (written additively), and `u ∈ G` has order two. With `η` of exponent one at the base place,
`ω = η / η^u` has exponents `1` and `-1` (mod three) at `0` and `u`; every nontrivial translation
changes it, so the `2 d` conjugates are pairwise inequivalent on inertia. -/
theorem sec3_2_omega_translates {G : Type*} [AddCommGroup G] [DecidableEq G] (u : G)
    (hu : u ≠ 0) (hu2 : u + u = 0) (g : G) (hg : g ≠ 0) :
    (fun x : G => (if x + g = 0 then (1 : ZMod 3) else 0) - (if x + g = u then 1 else 0)) ≠
      fun x : G => (if x = 0 then (1 : ZMod 3) else 0) - (if x = u then 1 else 0) :=
  sec3_2_omega_translates_proof u hu hu2 g hg

/-- Section 3.2: on the two cosets take the form with zero diagonal and off-diagonal entries `1`
and `ε` (`ε = 1` symmetric, `ε = -1` alternating). It is preserved by `diag(x, x⁻¹)` (as
`λ^u = λ⁻¹`), and an exchanging matrix preserves it exactly when the product of its off-diagonal
entries is `ε`. -/
theorem sec3_2_induced_form {K : Type*} [Field K] (ε : K) (hε : ε = 1 ∨ ε = -1) :
    (∀ x : K, x ≠ 0 →
        (!![x, 0; 0, x⁻¹]).transpose * !![0, 1; ε, 0] * !![x, 0; 0, x⁻¹] = !![0, 1; ε, 0]) ∧
      ∀ y z : K,
        ((!![0, y; z, 0]).transpose * !![0, 1; ε, 0] * !![0, y; z, 0] = !![0, 1; ε, 0] ↔
          y * z = ε) :=
  sec3_2_induced_form_proof ε hε

/-- Section 3.2: the factor `S̄ β` has sign `(-1)^a` and the induction of `λ` has sign `+1` for
`b = 0` (`a` odd) and `-1` for `b = 1` (`a` even); both give the same alternating sign. -/
theorem sec3_2_alternating_sign (a : ℕ) :
    (-1 : ℤ) ^ a * (-1) ^ (if Odd a then 0 else 1) = -1 :=
  sec3_2_alternating_sign_proof a

/-- Section 3.4: with `p > 13`, a generator of the mod-`p` cyclotomic image raised to the twelfth
power is different from one. -/
theorem sec3_4_twelfth_power (p : ℕ) [Fact p.Prime] (hp : 13 < p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) : g ^ 12 ≠ 1 :=
  sec3_4_twelfth_power_proof p hp g hg

/-- Section 3.5: for `h ≥ 5` a nontrivial normal subgroup of `S_h` has order at least `|A_h|`. -/
theorem sec3_5_normal_order (h : ℕ) (hh : 5 ≤ h) (N : Subgroup (Equiv.Perm (Fin h)))
    (hN : N.Normal) (hne : N ≠ ⊥) :
    Nat.card (alternatingGroup (Fin h)) ≤ Nat.card N :=
  sec3_5_normal_order_proof h hh N hN hne

/-! ## Section 4: the weight-zero comparison -/

/-- Lemma 4.2: an even number of copies of the regular action of a finite group acts by even
permutations. -/
theorem lem4_2_even_copies {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : ℕ)
    (hc : Even c) (g : G) :
    Equiv.Perm.sign (Equiv.prodCongrRight fun _ : Fin c => Equiv.mulLeft g) = 1 :=
  lem4_2_even_copies_proof c hc g

/-- Lemma 4.2: for a quadratic extension, `c` copies of the regular action give `c`
transpositions, which are even exactly when `c` is even (a multiple of four roots). -/
theorem lem4_2_quadratic_copies (c : ℕ) :
    Equiv.Perm.sign (Equiv.prodCongrRight fun _ : Fin c => Equiv.addLeft (1 : ZMod 2)) = 1 ↔
      Even c :=
  lem4_2_quadratic_copies_proof c

/-- Section 4.2: the Legendre curve `y^2 = x (x - 1) (x - λ)` has discriminant `16 λ² (λ - 1)²`
and `c₄ = 16 (λ² - λ + 1)`. -/
theorem sec4_2_legendre_invariants (l : ℤ) :
    (legendreCurve l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 ∧
      (legendreCurve l).c₄ = 16 * (l ^ 2 - l + 1) :=
  sec4_2_legendre_invariants_proof l

/-- Section 4.2: at an odd prime where `λ` has valuation one, the discriminant has valuation two
and the fourth invariant is a unit. -/
theorem sec4_2_legendre_valuations (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (l : ℤ)
    (hl : padicValInt q l = 1) :
    padicValInt q (legendreCurve l).Δ = 2 ∧ ¬ (q : ℤ) ∣ (legendreCurve l).c₄ :=
  sec4_2_legendre_valuations_proof q hq l hl

/-- Section 4.2: for a prime `q ≡ 1 mod 4`, `-1` is a square modulo `q` (the square used for the
splitness of the node at `q`). -/
theorem sec4_2_minus_one_square (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    IsSquare (-1 : ZMod q) :=
  sec4_2_minus_one_square_proof q hq

/-- Section 4.2: at a prime `z ≡ 3 mod 4` with `λ ≡ -1 mod z`, the affine Legendre curve has
exactly `z` points over `𝔽_z` (the count used for trace zero: with the point at infinity, `z + 1`
points), by pairing `x` with `-x`. -/
theorem sec4_2_trace_zero (z : ℕ) [Fact z.Prime] (hz : z % 4 = 3) (l : ZMod z) (hl : l = -1) :
    (Finset.univ.filter fun P : ZMod z × ZMod z =>
        P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - l)).card = z :=
  sec4_2_trace_zero_proof z hz l hl

/-- Section 4.2: `[u(x), diag(1, -1)] = u(2x)` on either root group. -/
theorem sec4_2_commutator {R : Type*} [CommRing R] (x : R) :
    !![1, x; 0, 1] * !![1, 0; 0, -1] * !![1, -x; 0, 1] * !![1, 0; 0, -1] = !![1, 2 * x; 0, 1] ∧
      !![1, 0; x, 1] * !![1, 0; 0, -1] * !![1, 0; -x, 1] * !![1, 0; 0, -1] =
        !![1, 0; 2 * x, 1] :=
  sec4_2_commutator_proof x

/-! ## Section 5.2: the odd-degree field -/

/-- Section 5.2: the fixed field of a Sylow two-subgroup of `S_h` has odd degree: the index is
odd. -/
theorem sec5_2_sylow_index_odd (h : ℕ) (H : Sylow 2 (Equiv.Perm (Fin h))) :
    Odd (H : Subgroup (Equiv.Perm (Fin h))).index :=
  sec5_2_sylow_index_odd_proof h H

/-- Section 5.2: for `h ≥ 5` the core of a Sylow two-subgroup of `S_h` is trivial, so the normal
closure of its fixed field is the whole symmetric field. -/
theorem sec5_2_sylow_core (h : ℕ) (hh : 5 ≤ h) (H : Sylow 2 (Equiv.Perm (Fin h))) :
    (H : Subgroup (Equiv.Perm (Fin h))).normalCore = ⊥ :=
  sec5_2_sylow_core_proof h hh H

/-- Section 5.3: with `P'` large enough that `X ⊆ Y J_j` and `Y' = Y ∩ X J_j`, one has
`J_j Y' = X J_j` (inside a finite Galois extension, `Y` Galois over the ground). -/
theorem sec5_3_tower_cut {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (Y J X : IntermediateField F L)
    [IsGalois F Y] (hX : X ≤ Y ⊔ J) : (Y ⊓ (X ⊔ J)) ⊔ J = X ⊔ J :=
  sec5_3_tower_cut_proof Y J X hX

/-- Section 5.3: with `b + 1` pairwise disjoint blocks of marker primes and at most `b` rational
primes below the ramification of `Y / F_0`, at least one block is entirely unramified. -/
theorem sec5_3_clean_block {P : Type*} {b : ℕ} (bad : Finset P)
    (blocks : Fin (b + 1) → Finset P) (hbad : bad.card ≤ b)
    (hd : Pairwise (Function.onFun Disjoint blocks)) :
    ∃ i, Disjoint (blocks i) bad :=
  sec5_3_clean_block_proof bad blocks hbad hd

/-! ## Section 6: the parahoric level -/

/-- Section 6.2: the diagonal Frobenius `A` and the logarithm `T` of a special string satisfy
`A T = s² T A` (this is `A T A⁻¹ = Q T` with `Q = s²` when `A` is invertible), and the Frobenius
entries at positions `i` and `j - 1 - i` multiply to `c²` (`= Q^(-(N-1))` in the paper), the
pairing of eigenvalues obtained by reversing the string. -/
theorem sec6_2_string_relations {K : Type*} [Field K] (j : ℕ) (c s x : K) (hs : s ≠ 0) :
    stringFrob j c s * jordanNil j x = s ^ 2 • (jordanNil j x * stringFrob j c s) ∧
      ∀ i : Fin j, stringFrob j c s i i * stringFrob j c s i.rev i.rev = c ^ 2 :=
  sec6_2_string_relations_proof j c s x hs

/-- Lemma 6.4: if `Q ≡ 1 mod p` and `j < p`, the index
`[P_j : I] = ∏_{i=1}^{j} (1 + Q + ⋯ + Q^(i-1))` is congruent to `j!` and prime to `p`. -/
theorem lem6_4_index_unit (p Q j : ℕ) (hp : p.Prime) (hQ : Q ≡ 1 [MOD p]) (hj : j < p) :
    (∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Q ^ k) ≡ j.factorial [MOD p] ∧
      ¬ p ∣ ∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Q ^ k :=
  lem6_4_index_unit_proof p Q j hp hQ hj

/-- Lemma 6.4: the order of `GL_j(𝔽_Q)` factors as `(Q - 1)^j Q^(j(j-1)/2)` times
`∏_{i=1}^{j} (1 + Q + ⋯ + Q^(i-1))`. The first factor is the order of the upper triangular
subgroup, which is not formalized here; the row proves the factorization only. -/
theorem lem6_4_index_formula (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] (j : ℕ) :
    Nat.card (GL (Fin j) 𝔽) = (Fintype.card 𝔽 - 1) ^ j * Fintype.card 𝔽 ^ (j * (j - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Fintype.card 𝔽 ^ k :=
  lem6_4_index_formula_proof 𝔽 j

/-- Section 6.6: blocks (strings) of sizes `b i ≥ 1`; an intersection matrix with entries at most
one, row sums `b i`, one column of size `j` (entries `x i`) and all other columns singletons
(entries `y i t`) exists exactly when `j` is at most the number of blocks: the column of size `j`
must occupy distinct rows, and this suffices. -/
theorem sec6_6_parabolic_criterion {ι : Type*} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (j : ℕ) :
    (∃ (x : ι → ℕ) (y : ι → Fin ((∑ i, b i) - j) → ℕ),
      (∀ i, x i ≤ 1) ∧ (∀ i t, y i t ≤ 1) ∧ (∑ i, x i) = j ∧
      (∀ t, (∑ i, y i t) = 1) ∧ (∀ i, x i + (∑ t, y i t) = b i)) ↔
      j ≤ Fintype.card ι :=
  sec6_6_parabolic_criterion_proof b hb j

/-- Section 6.6: each orbit term has at most as many strings as the corresponding Galois term;
if the total is at least the Galois total, equality holds term by term. -/
theorem sec6_6_saturation {ι : Type*} [Fintype ι] (aut gal : ι → ℕ)
    (h : ∀ i, aut i ≤ gal i) (ht : (∑ i, gal i) ≤ ∑ i, aut i) : ∀ i, aut i = gal i :=
  sec6_6_saturation_proof aut gal h ht

/-- Section 6.6: if the partial sums of the Galois block lengths are at most the corresponding
automorphic sums and the totals agree, the Galois partition has at least as many parts. -/
theorem sec6_6_dominance_parts (l₁ l₂ : List ℕ) (hpos : ∀ x ∈ l₂, 0 < x)
    (hdom : ∀ t, (l₁.take t).sum ≤ (l₂.take t).sum) (htot : l₁.sum = l₂.sum) :
    l₂.length ≤ l₁.length :=
  sec6_6_dominance_parts_proof l₁ l₂ hpos hdom htot

/-! ## Section 7: temperedness and strong transfers -/

/-- Section 7.1: the arithmetic determinant of `Sym^a` is the binary determinant raised to the
power `a (a + 1)/2`, on the roots: `∏_{i ≤ a} α^(a-i) β^i = (α β)^(a(a+1)/2)`. -/
theorem sec7_1_sym_det {R : Type*} [CommMonoid R] (α β : R) (a : ℕ) :
    ∏ i ∈ Finset.range (a + 1), α ^ (a - i) * β ^ i = (α * β) ^ (a * (a + 1) / 2) :=
  sec7_1_sym_det_proof α β a

/-- Section 7.1 (Theorem C at a spherical place): Satake roots `α, β` with `|α β| = 1`. The
hypothesis is what Proposition 6.1, [Va, Theorem 1] and [JS, Part I, Corollary (2.5)] supply for
every `a ≥ 1`: at a spherical place above `v` of residue degree `f` the unitary roots are
`(α^(a-i) β^i)^f` and are bounded by `q_v^(f/2)`. Then both roots have absolute value one. -/
theorem thmC_power_bound (α β : ℂ) (q : ℝ) (hq : 0 < q) (hdet : ‖α * β‖ = 1)
    (hJS : ∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧
      ∀ i ≤ a, ‖(α ^ (a - i) * β ^ i) ^ f‖ ≤ q ^ ((f : ℝ) / 2)) :
    ‖α‖ = 1 ∧ ‖β‖ = 1 :=
  thmC_power_bound_proof α β q hq hdet hJS

/-- Section 7.2: a generic unitary local parameter (string centers strictly between `-1/2` and
`1/2`) with the Weil support of a tempered parameter (all centers `0`) has exactly that parameter,
including the Weil types and the multiplicities of the strings. -/
theorem sec7_2_tempered_recovery {T : Type*} (A B : Multiset (T × ℕ × ℝ))
    (ha : ∀ s ∈ A, -1 < 2 * s.2.2 ∧ 2 * s.2.2 < 1) (hb : ∀ t ∈ B, t.2.2 = 0)
    (heq : A.bind stringWeights = B.bind stringWeights) : A = B :=
  sec7_2_tempered_recovery_proof A B ha hb heq

/-! ## Section 8.2: class laws -/

/-- Section 8.2: a finite measure on the classes of `U(2)` (a swap-invariant measure on the
eigenvalue torus) is determined by the integrals of the irreducible characters
`det^l · tr Sym^a`, `l ∈ ℤ`, `a ≥ 0`. -/
theorem sec8_2_class_law_unique (μ ν : Measure (Circle × Circle)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ.map Prod.swap = μ) (hν : ν.map Prod.swap = ν)
    (h : ∀ (l : ℤ) (a : ℕ),
      ∫ z, u2Char l a (z.1 : ℂ) (z.2 : ℂ) ∂μ = ∫ z, u2Char l a (z.1 : ℂ) (z.2 : ℂ) ∂ν) :
    μ = ν :=
  sec8_2_class_law_unique_proof μ ν hμ hν h

/-- Section 8.2: the joint law of two `U(2)` classes is determined by the integrals of the
products of irreducible characters. -/
theorem sec8_2_joint_class_law_unique (μ ν : Measure ((Circle × Circle) × (Circle × Circle)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ₁ : μ.map (Prod.map Prod.swap id) = μ) (hμ₂ : μ.map (Prod.map id Prod.swap) = μ)
    (hν₁ : ν.map (Prod.map Prod.swap id) = ν) (hν₂ : ν.map (Prod.map id Prod.swap) = ν)
    (h : ∀ (l₁ l₂ : ℤ) (a₁ a₂ : ℕ),
      ∫ z, u2Char l₁ a₁ (z.1.1 : ℂ) (z.1.2 : ℂ) * u2Char l₂ a₂ (z.2.1 : ℂ) (z.2.2 : ℂ) ∂μ =
        ∫ z, u2Char l₁ a₁ (z.1.1 : ℂ) (z.1.2 : ℂ) * u2Char l₂ a₂ (z.2.1 : ℂ) (z.2.2 : ℂ) ∂ν) :
    μ = ν :=
  sec8_2_joint_class_law_unique_proof μ ν hμ₁ hμ₂ hν₁ hν₂ h

/-- Section 8.2: on the eigenvalue torus of `U(2)`, laws invariant under exchanging the
eigenvalues converge weakly as soon as the integrals of every irreducible character
`det^l · tr Sym^a` converge (along any filter). The analytic limits of these integrals are not
formalized here. -/
theorem sec8_2_class_law_convergence {ι : Type*} (F : Filter ι)
    (μ : ι → ProbabilityMeasure (Circle × Circle)) (ν : ProbabilityMeasure (Circle × Circle))
    (hμ : ∀ i, (μ i : Measure (Circle × Circle)).map Prod.swap = μ i)
    (hν : (ν : Measure (Circle × Circle)).map Prod.swap = ν)
    (h : ∀ (l : ℤ) (a : ℕ), Filter.Tendsto
      (fun i => ∫ z : Circle × Circle, u2Char l a z.1 z.2 ∂(μ i : Measure (Circle × Circle))) F
      (nhds (∫ z : Circle × Circle, u2Char l a z.1 z.2 ∂(ν : Measure (Circle × Circle))))) :
    Filter.Tendsto μ F (nhds ν) :=
  sec8_2_class_law_convergence_proof F μ ν hμ hν h

/-- Section 8.2: the joint law of two classes converges weakly as soon as the integrals of all
products of irreducible characters converge (along any filter). -/
theorem sec8_2_joint_class_law_convergence {ι : Type*} (F : Filter ι)
    (μ : ι → ProbabilityMeasure ((Circle × Circle) × (Circle × Circle)))
    (ν : ProbabilityMeasure ((Circle × Circle) × (Circle × Circle)))
    (hμ₁ : ∀ i, (μ i : Measure ((Circle × Circle) × (Circle × Circle))).map
      (Prod.map Prod.swap id) = μ i)
    (hμ₂ : ∀ i, (μ i : Measure ((Circle × Circle) × (Circle × Circle))).map
      (Prod.map id Prod.swap) = μ i)
    (hν₁ : (ν : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map Prod.swap id) = ν)
    (hν₂ : (ν : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map id Prod.swap) = ν)
    (h : ∀ (l₁ l₂ : ℤ) (a₁ a₂ : ℕ), Filter.Tendsto
      (fun i => ∫ z : (Circle × Circle) × (Circle × Circle),
        u2Char l₁ a₁ z.1.1 z.1.2 * u2Char l₂ a₂ z.2.1 z.2.2
          ∂(μ i : Measure ((Circle × Circle) × (Circle × Circle)))) F
      (nhds (∫ z : (Circle × Circle) × (Circle × Circle),
        u2Char l₁ a₁ z.1.1 z.1.2 * u2Char l₂ a₂ z.2.1 z.2.2
          ∂(ν : Measure ((Circle × Circle) × (Circle × Circle)))))) :
    Filter.Tendsto μ F (nhds ν) :=
  sec8_2_joint_class_law_convergence_proof F μ ν hμ₁ hμ₂ hν₁ hν₂ h

/-- Section 8.2: with the trace of `Sym^a` at the class of `SU(2)` with eigenvalues `e^{± i θ}`
written as `∑_{i ≤ a} cos((a - 2 i) θ)`, its integral against the density `(2/π) sin² θ` on
`[0, π]` is `1` for `a = 0` and `0` for `a ≥ 1`. (That this density is the image of Haar measure
on the classes of `SU(2)`, the Weyl integration formula, is not formalized here.) -/
theorem sec8_2_sato_tate_moments (a : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (∑ i ∈ Finset.range (a + 1), Real.cos (((a : ℝ) - 2 * (i : ℝ)) * θ)) *
          (2 / Real.pi * Real.sin θ ^ 2) =
      if a = 0 then 1 else 0 :=
  sec8_2_sato_tate_moments_proof a

/-- Section 8.2: even powers alone test only functions invariant under `g ↦ -g`:
`tr Sym^a (-g) = (-1)^a tr Sym^a (g)`, so the odd powers supply the missing characters. -/
theorem sec8_2_sign_parity (l : ℤ) (a : ℕ) (x y : ℂ) :
    u2Char l a (-x) (-y) = (-1) ^ a * u2Char l a x y :=
  sec8_2_sign_parity_proof l a x y

end SymPowCM
