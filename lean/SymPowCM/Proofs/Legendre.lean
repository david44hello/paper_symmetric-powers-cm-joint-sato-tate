-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proofs: Section 4.2 (the Legendre curve) and Section 3.4 (twelfth powers)

Proofs of the rows `sec4_2_legendre_invariants`, `sec4_2_legendre_valuations`,
`sec4_2_minus_one_square`, `sec4_2_trace_zero`, `sec4_2_commutator` and `sec3_4_twelfth_power`.
-/

@[expose] public section

namespace SymPowCM

/-! ## Section 3.4 -/

theorem sec3_4_twelfth_power_proof (p : ℕ) [Fact p.Prime] (hp : 13 < p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) : g ^ 12 ≠ 1 := by
  intro h
  have hdvd := orderOf_dvd_of_pow_eq_one h
  rw [hg] at hdvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-! ## Section 4.2: invariants and valuations -/

theorem sec4_2_legendre_invariants_proof (l : ℤ) :
    (legendreCurve l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 ∧
      (legendreCurve l).c₄ = 16 * (l ^ 2 - l + 1) := by
  constructor <;>
    simp only [legendreCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
    ring

/-- An odd prime does not divide `16`. -/
theorem not_dvd_sixteen (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) : ¬ (q : ℤ) ∣ 16 := by
  intro h
  have h16 : q ∣ 16 := by exact_mod_cast h
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num] at h16
  have h2 : q ∣ 2 := (Fact.out : q.Prime).dvd_of_dvd_pow h16
  exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

theorem sec4_2_legendre_valuations_proof (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (l : ℤ)
    (hl : padicValInt q l = 1) :
    padicValInt q (legendreCurve l).Δ = 2 ∧ ¬ (q : ℤ) ∣ (legendreCurve l).c₄ := by
  obtain ⟨hΔ, hc₄⟩ := sec4_2_legendre_invariants_proof l
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl
  have hdl : (q : ℤ) ∣ l := by
    have hpow := padicValInt_dvd (p := q) l
    rwa [hl, pow_one] at hpow
  have hq16 := not_dvd_sixteen q hq
  have hl1 : ¬ (q : ℤ) ∣ (l - 1) := by
    intro h
    have hone : (q : ℤ) ∣ l - (l - 1) := dvd_sub hdl h
    rw [sub_sub_cancel] at hone
    exact hqp.not_dvd_one hone
  have hl10 : l - 1 ≠ 0 := fun h => hl1 (h ▸ dvd_zero _)
  have h160 : (16 : ℤ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · have hprod : (legendreCurve l).Δ = 16 * l * l * ((l - 1) * (l - 1)) := by
      rw [hΔ]; ring
    have e1 := padicValInt.mul (p := q) (mul_ne_zero (mul_ne_zero h160 hl0) hl0)
      (mul_ne_zero hl10 hl10)
    have e2 := padicValInt.mul (p := q) (mul_ne_zero h160 hl0) hl0
    have e3 := padicValInt.mul (p := q) h160 hl0
    have e4 := padicValInt.mul (p := q) hl10 hl10
    have v16 := padicValInt.eq_zero_of_not_dvd hq16
    have vl1 := padicValInt.eq_zero_of_not_dvd hl1
    rw [hprod]
    omega
  · rw [hc₄]
    intro h
    rcases hqp.dvd_or_dvd h with h16 | hpoly
    · exact hq16 h16
    · have hll : (q : ℤ) ∣ l * (l - 1) := Dvd.dvd.mul_right hdl (l - 1)
      have hone : (q : ℤ) ∣ (l ^ 2 - l + 1) - l * (l - 1) := dvd_sub hpoly hll
      rw [show l ^ 2 - l + 1 - l * (l - 1) = 1 by ring] at hone
      exact hqp.not_dvd_one hone

/-! ## Section 4.2: the node is split, the trace is zero -/

theorem sec4_2_minus_one_square_proof (q : ℕ) [Fact q.Prime] (hq : q % 4 = 1) :
    IsSquare (-1 : ZMod q) :=
  ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)

/-- Over a finite field of odd characteristic, the number of square roots of `a`, counted
in `ℤ`, is `1 + χ(a)` for the quadratic character `χ`. -/
theorem card_sqrts_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (a : F) :
    ((Finset.univ.filter fun y : F => y ^ 2 = a).card : ℤ) = quadraticChar F a + 1 := by
  rw [← quadraticChar_card_sqrts hF a, Set.toFinset_ofPred]

/-- If `-1` is not a square in a finite field of odd characteristic and `f` is odd, then the
affine curve `y^2 = f x` has exactly as many points as the field has elements: the quadratic
character sums of `f x` and `f (-x) = -f x` cancel. -/
theorem card_points_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hneg : ¬ IsSquare (-1 : F)) (f : F → F) (hf : ∀ x, f (-x) = -f x) :
    (Finset.univ.filter fun P : F × F => P.2 ^ 2 = f P.1).card = Fintype.card F := by
  have hχ : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hneg
  have hsum : ((Finset.univ.filter fun P : F × F => P.2 ^ 2 = f P.1).card : ℤ) =
      ∑ x : F, (quadraticChar F (f x) + 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← card_sqrts_eq hF (f x), Finset.card_filter]
    push_cast
    rfl
  have hreflect : ∑ x : F, quadraticChar F (f (-x)) = ∑ x : F, quadraticChar F (f x) :=
    Fintype.sum_equiv (Equiv.neg F) (fun x => quadraticChar F (f (-x)))
      (fun x => quadraticChar F (f x)) (fun _ => rfl)
  have hnegate : ∑ x : F, quadraticChar F (f (-x)) = -∑ x : F, quadraticChar F (f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf, show -f x = -1 * f x by ring, map_mul, hχ]
    ring
  have hzero : ∑ x : F, quadraticChar F (f x) = 0 := by linarith
  have hint : ((Finset.univ.filter fun P : F × F => P.2 ^ 2 = f P.1).card : ℤ) =
      Fintype.card F := by
    rw [hsum, Finset.sum_add_distrib, hzero]
    simp
  exact_mod_cast hint

theorem sec4_2_trace_zero_proof (z : ℕ) [Fact z.Prime] (hz : z % 4 = 3) (l : ZMod z)
    (hl : l = -1) :
    (Finset.univ.filter fun P : ZMod z × ZMod z =>
        P.2 ^ 2 = P.1 * (P.1 - 1) * (P.1 - l)).card = z := by
  subst hl
  have hF : ringChar (ZMod z) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hneg : ¬ IsSquare (-1 : ZMod z) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hz
  have hcount := card_points_of_odd hF hneg (fun x => x * (x - 1) * (x - -1))
    (fun x => by ring)
  rw [ZMod.card] at hcount
  exact hcount

/-! ## Section 4.2: a commutator in the root groups -/

theorem sec4_2_commutator_proof {R : Type*} [CommRing R] (x : R) :
    !![1, x; 0, 1] * !![1, 0; 0, -1] * !![1, -x; 0, 1] * !![1, 0; 0, -1] = !![1, 2 * x; 0, 1] ∧
      !![1, 0; x, 1] * !![1, 0; 0, -1] * !![1, 0; -x, 1] * !![1, 0; 0, -1] =
        !![1, 0; 2 * x, 1] := by
  constructor <;>
    · simp only [Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [two_mul]

end SymPowCM
