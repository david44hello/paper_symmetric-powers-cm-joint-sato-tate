-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-! The index used for normalizing the parahoric trace. -/
public section

namespace SymPowCM

open Finset

private theorem shifted_product (j : ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ Icc 1 j, f i) = ∏ i ∈ range j, f (i + 1) := by
  have hi : Ico 1 (j + 1) = Icc 1 j := by ext; simp
  simpa [Nat.Ico_zero_eq_range, hi] using
    (prod_Ico_add' f 0 j 1).symm

theorem lem6_4_index_unit_proof (p Q j : ℕ) (hp : p.Prime) (hQ : Q ≡ 1 [MOD p]) (hj : j < p) :
    (∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Q ^ k) ≡ j.factorial [MOD p] ∧
      ¬ p ∣ ∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Q ^ k := by
  have hcast : (Q : ZMod p) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hQ
  have he : ((∏ i ∈ Icc 1 j, ∑ k ∈ range i, Q ^ k : ℕ) : ZMod p) = (j.factorial : ZMod p) := by
    rw [shifted_product, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro i _
    simp [Nat.cast_sum, hcast]
  refine ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp he, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, he, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
  exact hj.not_ge

private theorem gl_product (q j : ℕ) (hq : 1 ≤ q) :
    (∏ i ∈ range j, (q ^ j - q ^ i)) =
      (q - 1) ^ j * q ^ (j * (j - 1) / 2) * ∏ i ∈ Icc 1 j, ∑ k ∈ range i, q ^ k := by
  have hrev : (∏ i ∈ range j, ∑ k ∈ range (j - i), q ^ k) =
      ∏ i ∈ Icc 1 j, ∑ k ∈ range i, q ^ k := by
    rw [shifted_product, ← prod_range_reflect (fun i => ∑ k ∈ range (i+1), q ^ k)]
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show j - 1 - i + 1 = j - i by omega]
  calc
    _ = ∏ i ∈ range j, (q - 1) * q ^ i * ∑ k ∈ range (j - i), q ^ k := by
      refine prod_congr rfl ?_
      intro i hi
      rw [mul_comm (q - 1), mul_assoc, mul_comm (q - 1), geom_sum_mul_of_one_le hq,
        Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
        prod_pow_eq_pow_sum, sum_range_id, hrev]

theorem lem6_4_index_formula_proof (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] (j : ℕ) :
    Nat.card (GL (Fin j) 𝔽) = (Fintype.card 𝔽 - 1) ^ j * Fintype.card 𝔽 ^ (j * (j - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 j, ∑ k ∈ Finset.range i, Fintype.card 𝔽 ^ k := by
  rw [Matrix.card_GL_field, Fin.prod_univ_eq_prod_range
    (fun i => Fintype.card 𝔽 ^ j - Fintype.card 𝔽 ^ i)]
  exact gl_product _ _ Fintype.card_pos

end SymPowCM
