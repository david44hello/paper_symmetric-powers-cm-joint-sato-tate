-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-! Determinants and the power estimate with varying residue degree. -/

public section

namespace SymPowCM

open Finset

theorem sec7_1_sym_det_proof {R : Type*} [CommMonoid R] (α β : R) (a : ℕ) :
    ∏ i ∈ Finset.range (a + 1), α ^ (a - i) * β ^ i = (α * β) ^ (a * (a + 1) / 2) := by
  have href : (∏ i ∈ range (a + 1), α ^ (a - i)) = ∏ i ∈ range (a + 1), α ^ i := by
    simpa using prod_range_reflect (fun i => α ^ i) (a + 1)
  rw [prod_mul_distrib, href, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (a + 1), mul_pow]

private theorem endpoint (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q)
    (h : ∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧ (x ^ a) ^ f ≤ q ^ ((f : ℝ) / 2)) :
    x ≤ 1 := by
  by_contra! hx'
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (max 1 (q ^ (1 / 2 : ℝ))) hx'
  rw [max_lt_iff] at ha
  have ha0 : 1 ≤ a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at ha)
  obtain ⟨f, hf, hfq⟩ := h a ha0
  rw [show (f : ℝ) / 2 = (1 / 2 : ℝ) * f by ring,
    Real.rpow_mul_natCast hq.le] at hfq
  exact ha.2.not_ge ((pow_le_pow_iff_left₀ (pow_nonneg hx _) (Real.rpow_nonneg hq.le _)
    (Nat.ne_of_gt hf)).mp hfq)

theorem thmC_power_bound_proof (α β : ℂ) (q : ℝ) (hq : 0 < q) (hdet : ‖α * β‖ = 1)
    (hJS : ∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧
      ∀ i ≤ a, ‖(α ^ (a - i) * β ^ i) ^ f‖ ≤ q ^ ((f : ℝ) / 2)) :
    ‖α‖ = 1 ∧ ‖β‖ = 1 := by
  have hα := endpoint ‖α‖ q (norm_nonneg _) hq fun a ha => by
    obtain ⟨f, hf, hb⟩ := hJS a ha
    exact ⟨f, hf, by simpa [norm_pow] using hb 0 (Nat.zero_le a)⟩
  have hβ := endpoint ‖β‖ q (norm_nonneg _) hq fun a ha => by
    obtain ⟨f, hf, hb⟩ := hJS a ha
    exact ⟨f, hf, by simpa [norm_pow] using hb a le_rfl⟩
  rw [norm_mul] at hdet
  constructor <;> nlinarith [norm_nonneg α, norm_nonneg β]

end SymPowCM
