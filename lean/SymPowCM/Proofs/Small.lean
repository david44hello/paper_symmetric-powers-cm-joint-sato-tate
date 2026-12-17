-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Small rows

Proofs of the short paper rows: the weight-twist arithmetic of Section 1.3,
the residual pairing computations of Section 3.2, the permutation signs of Lemma 4.2, the string
relations of Section 6.2 and the sign parity of Section 8.2.
-/

@[expose] public section

namespace SymPowCM

/-- Section 1.3: the shifts `k_τ = (W - m_τ)/2 - h_τ`. -/
theorem sec1_3_same_parity_twist_proof {E : Type*} (c : E → E) (h m : E → ℤ) (w W : ℤ)
    (hm : ∀ τ, m (c τ) = m τ) (hw : ∀ τ, h τ + h (c τ) + m τ = w)
    (hpar : ∀ τ, 2 ∣ W - m τ) :
    ∃ k : E → ℤ, (∀ τ, 2 * k τ = W - m τ - 2 * h τ) ∧
      (∀ τ, 2 * h τ + m τ + 2 * k τ = W) ∧ (∀ τ, k τ + k (c τ) = W - w) := by
  refine ⟨fun τ => (W - m τ - 2 * h τ) / 2, ?_, ?_, ?_⟩
  · intro τ
    show 2 * ((W - m τ - 2 * h τ) / 2) = W - m τ - 2 * h τ
    have h1 := hpar τ
    omega
  · intro τ
    show 2 * h τ + m τ + 2 * ((W - m τ - 2 * h τ) / 2) = W
    have h1 := hpar τ
    omega
  · intro τ
    show (W - m τ - 2 * h τ) / 2 + (W - m (c τ) - 2 * h (c τ)) / 2 = W - w
    have h1 := hpar τ
    have h2 := hm τ
    have h3 := hw τ
    omega

/-- Section 1.3, converse: equal determinant labels force one parity of the gaps. -/
theorem sec1_3_twist_forces_parity_proof {E : Type*} (h m k : E → ℤ) (W : ℤ)
    (hk : ∀ τ, 2 * h τ + m τ + 2 * k τ = W) : ∀ τ σ, m τ % 2 = m σ % 2 := by
  intro τ σ
  have h1 := hk τ
  have h2 := hk σ
  omega

/-- Section 3.2: evaluating at the base place separates `ω` from its nontrivial translates. -/
theorem sec3_2_omega_translates_proof {G : Type*} [AddCommGroup G] [DecidableEq G] (u : G)
    (hu : u ≠ 0) (hu2 : u + u = 0) (g : G) (hg : g ≠ 0) :
    (fun x : G => (if x + g = 0 then (1 : ZMod 3) else 0) - (if x + g = u then 1 else 0)) ≠
      fun x : G => (if x = 0 then (1 : ZMod 3) else 0) - (if x = u then 1 else 0) := by
  intro hfun
  have h0 := congrFun hfun 0
  simp only [zero_add, hg, Ne.symm hu, ↓reduceIte] at h0
  split_ifs at h0 <;> revert h0 <;> decide

/-- Section 3.2: the induced form and its stabilizers. -/
theorem sec3_2_induced_form_proof {K : Type*} [Field K] (ε : K) (hε : ε = 1 ∨ ε = -1) :
    (∀ x : K, x ≠ 0 →
        (!![x, 0; 0, x⁻¹]).transpose * !![0, 1; ε, 0] * !![x, 0; 0, x⁻¹] = !![0, 1; ε, 0]) ∧
      ∀ y z : K,
        ((!![0, y; z, 0]).transpose * !![0, 1; ε, 0] * !![0, y; z, 0] = !![0, 1; ε, 0] ↔
          y * z = ε) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  constructor
  · intro x hx
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
    field_simp
  · intro y z
    have key : (!![0, y; z, 0]).transpose * !![0, 1; ε, 0] * !![0, y; z, 0] =
        !![0, ε * (y * z); y * z, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [key]
    constructor
    · intro hM
      have h10 := congrFun (congrFun hM 1) 0
      simpa using h10
    · intro hyz
      rw [hyz, hε2]

/-- Section 3.2: both cases give the alternating sign. -/
theorem sec3_2_alternating_sign_proof (a : ℕ) :
    (-1 : ℤ) ^ a * (-1) ^ (if Odd a then 0 else 1) = -1 := by
  split_ifs with ha
  · rw [ha.neg_one_pow]
    norm_num
  · have he : Even a := by simpa using ha
    rw [he.neg_one_pow]
    norm_num

/-- Lemma 4.2: an even number of copies of a permutation is an even permutation. -/
theorem lem4_2_even_copies_proof {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : ℕ)
    (hc : Even c) (g : G) :
    Equiv.Perm.sign (Equiv.prodCongrRight fun _ : Fin c => Equiv.mulLeft g) = 1 := by
  rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hc
  rw [pow_add, ← mul_pow, Int.units_mul_self, one_pow]

/-- The translation by one on `ZMod 2` is the transposition of its two elements. -/
theorem addLeft_one_zmod_two_eq_swap : Equiv.addLeft (1 : ZMod 2) = Equiv.swap 0 1 := by
  ext x
  fin_cases x <;> rfl

/-- Lemma 4.2: `c` transpositions are even exactly when `c` is even. -/
theorem lem4_2_quadratic_copies_proof (c : ℕ) :
    Equiv.Perm.sign (Equiv.prodCongrRight fun _ : Fin c => Equiv.addLeft (1 : ZMod 2)) = 1 ↔
      Even c := by
  rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    addLeft_one_zmod_two_eq_swap, Equiv.Perm.sign_swap (by decide)]
  exact neg_one_pow_eq_one_iff_even (by decide)

/-- Section 6.2: `A T = s² T A` and the reversed Frobenius entries multiply to `c²`. -/
theorem sec6_2_string_relations_proof {K : Type*} [Field K] (j : ℕ) (c s x : K) (hs : s ≠ 0) :
    stringFrob j c s * jordanNil j x = s ^ 2 • (jordanNil j x * stringFrob j c s) ∧
      ∀ i : Fin j, stringFrob j c s i i * stringFrob j c s i.rev i.rev = c ^ 2 := by
  constructor
  · ext r t
    simp only [stringFrob, jordanNil, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs with hrt
    · have ht : ((t : ℕ) : ℤ) = ((r : ℕ) : ℤ) + 1 := by omega
      rw [ht]
      have he : (j : ℤ) - 1 - 2 * ((r : ℕ) : ℤ) = 2 + ((j : ℤ) - 1 - 2 * (((r : ℕ) : ℤ) + 1)) := by
        ring
      rw [he, zpow_add₀ hs, zpow_two]
      ring
    · simp
  · intro i
    simp only [stringFrob, Matrix.diagonal_apply_eq, Fin.val_rev]
    have hi := i.isLt
    have hrev : ((j - ((i : ℕ) + 1) : ℕ) : ℤ) = (j : ℤ) - 1 - ((i : ℕ) : ℤ) := by omega
    rw [hrev]
    have he : (j : ℤ) - 1 - 2 * ((j : ℤ) - 1 - ((i : ℕ) : ℤ)) =
        -((j : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) := by ring
    rw [he, zpow_neg]
    have hz : s ^ ((j : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hz]
    ring

/-- Section 8.2: `det^l · tr Sym^a` at `(-x, -y)` is `(-1)^a` times its value at `(x, y)`. -/
theorem sec8_2_sign_parity_proof (l : ℤ) (a : ℕ) (x y : ℂ) :
    u2Char l a (-x) (-y) = (-1) ^ a * u2Char l a x y := by
  simp only [u2Char, neg_mul_neg]
  rw [mul_left_comm ((-1 : ℂ) ^ a)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [neg_pow x, neg_pow y,
    show (-1 : ℂ) ^ a = (-1) ^ (a - i) * (-1) ^ i by rw [← pow_add, Nat.sub_add_cancel hia]]
  ring

end SymPowCM
