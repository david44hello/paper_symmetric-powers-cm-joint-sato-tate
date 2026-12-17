-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Section 8.2: the Sato–Tate moments of the symmetric-power characters on `SU(2)`.

The character sum times `sin θ` telescopes to `sin ((a + 1) θ)`, so the integrand equals
`π⁻¹ (cos (a θ) - cos ((a + 2) θ))`, and `∫₀^π cos (k θ) dθ` is `π` for `k = 0` and `0` otherwise. -/

@[expose] public section

namespace SymPowCM

open Real

/-- Product to sum: `2 sin θ cos (x θ) = sin ((x + 1) θ) - sin ((x - 1) θ)`. -/
theorem two_sin_mul_cos_mul (x θ : ℝ) :
    2 * sin θ * cos (x * θ) = sin ((x + 1) * θ) - sin ((x - 1) * θ) := by
  rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
  ring

/-- The telescoping identity `2 sin θ · ∑_{i ≤ a} cos ((a - 2 i) θ) = 2 sin ((a + 1) θ)`. -/
theorem two_sin_mul_sum_cos (a : ℕ) (θ : ℝ) :
    2 * sin θ * ∑ i ∈ Finset.range (a + 1), cos (((a : ℝ) - 2 * (i : ℝ)) * θ) =
      2 * sin (((a : ℝ) + 1) * θ) := by
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (a + 1),
      2 * sin θ * cos (((a : ℝ) - 2 * (i : ℝ)) * θ) =
        sin (((a : ℝ) - 2 * (i : ℝ) + 1) * θ) -
          sin (((a : ℝ) - 2 * ((i + 1 : ℕ) : ℝ) + 1) * θ) := by
    intro i _
    rw [two_sin_mul_cos_mul]
    congr 2
    all_goals (push_cast; ring)
  rw [Finset.sum_congr rfl hterm]
  refine (Finset.sum_range_sub' (fun i : ℕ => sin (((a : ℝ) - 2 * (i : ℝ) + 1) * θ))
    (a + 1)).trans ?_
  have hfirst : ((a : ℝ) - 2 * ((0 : ℕ) : ℝ) + 1) * θ = ((a : ℝ) + 1) * θ := by
    push_cast; ring
  have hlast : ((a : ℝ) - 2 * ((a + 1 : ℕ) : ℝ) + 1) * θ = -(((a : ℝ) + 1) * θ) := by
    push_cast; ring
  simp only [hfirst, hlast, sin_neg]
  ring

/-- The Sato–Tate integrand as a difference of two cosines. -/
theorem sato_tate_integrand_eq (a : ℕ) (θ : ℝ) :
    (∑ i ∈ Finset.range (a + 1), cos (((a : ℝ) - 2 * (i : ℝ)) * θ)) *
        (2 / π * sin θ ^ 2) =
      π⁻¹ * (cos ((a : ℝ) * θ) - cos (((a + 2 : ℕ) : ℝ) * θ)) := by
  have hsum := two_sin_mul_sum_cos a θ
  calc (∑ i ∈ Finset.range (a + 1), cos (((a : ℝ) - 2 * (i : ℝ)) * θ)) *
        (2 / π * sin θ ^ 2)
      = π⁻¹ * ((2 * sin θ * ∑ i ∈ Finset.range (a + 1),
          cos (((a : ℝ) - 2 * (i : ℝ)) * θ)) * sin θ) := by ring
    _ = π⁻¹ * (2 * sin (((a : ℝ) + 1) * θ) * sin θ) := by rw [hsum]
    _ = π⁻¹ * (cos ((a : ℝ) * θ) - cos (((a + 2 : ℕ) : ℝ) * θ)) := by
      congr 1
      have hlow : (a : ℝ) * θ = ((a : ℝ) + 1) * θ - θ := by ring
      have hhigh : ((a + 2 : ℕ) : ℝ) * θ = ((a : ℝ) + 1) * θ + θ := by push_cast; ring
      rw [hlow, hhigh, cos_sub, cos_add]
      ring

/-- `∫₀^π cos (k θ) dθ` is `π` for `k = 0` and `0` for every natural `k ≥ 1`. -/
theorem integral_cos_nat_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) = if k = 0 then π else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos]
    simp [hk.ne', sin_nat_mul_pi]

/-- Section 8.2: the Sato–Tate moments of the characters of `Sym^a`. -/
theorem sec8_2_sato_tate_moments_proof (a : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (∑ i ∈ Finset.range (a + 1), Real.cos (((a : ℝ) - 2 * (i : ℝ)) * θ)) *
          (2 / Real.pi * Real.sin θ ^ 2) =
      if a = 0 then 1 else 0 := by
  simp_rw [sato_tate_integrand_eq]
  have hlow : Continuous fun θ : ℝ => cos ((a : ℝ) * θ) := by fun_prop
  have hhigh : Continuous fun θ : ℝ => cos (((a + 2 : ℕ) : ℝ) * θ) := by fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hlow.intervalIntegrable _ _) (hhigh.intervalIntegrable _ _),
    integral_cos_nat_mul, integral_cos_nat_mul]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [pi_ne_zero]
  · simp [ha.ne']

end SymPowCM
