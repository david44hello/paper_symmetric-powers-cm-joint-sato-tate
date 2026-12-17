-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Analysis.RCLike.BoundedContinuous
import Mathlib.Tactic.Ring

/-! Uniqueness of class laws from the character tests on one or two copies of U(2). -/
public section

namespace SymPowCM

open MeasureTheory BoundedContinuousFunction

private theorem torus_ext {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] [CompactSpace X]
    {Λ : Type*} [AddCommGroup Λ]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : Λ → X → ℂ) (hc : ∀ a, Continuous (f a))
    (h0 : ∀ x, f 0 x = 1)
    (hm : ∀ a b x, f (a + b) x = f a x * f b x)
    (hs : ∀ a x, f (-a) x = star (f a x))
    (sep : ∀ x y, x ≠ y → ∃ a, f a x ≠ f a y)
    (he : ∀ a, ∫ x, f a x ∂μ = ∫ x, f a x ∂ν) : μ = ν := by
  let v : Λ → X →ᵇ ℂ := fun a => mkOfCompact ⟨f a, hc a⟩
  let M : Submonoid (X →ᵇ ℂ) :=
    { carrier := Set.range v
      one_mem' := ⟨0, BoundedContinuousFunction.ext (h0 ·)⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a+b, BoundedContinuousFunction.ext (hm a b ·)⟩ }
  let A := Algebra.adjoin ℂ (M : Set (X →ᵇ ℂ))
  have hspan (g : X →ᵇ ℂ) : g ∈ A ↔ g ∈ Submodule.span ℂ (M : Set (X →ᵇ ℂ)) := by
    change g ∈ A.toSubmodule ↔ _
    rw [show A.toSubmodule = _ from Algebra.adjoin_eq_span ℂ (M : Set (X →ᵇ ℂ)), M.closure_eq]
  have hstar {g : X →ᵇ ℂ} (hg : g ∈ A) : star g ∈ A := by
    rw [hspan] at hg ⊢
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨a, rfl⟩ := h
      exact Submodule.subset_span (show star (v a) ∈ M from
        ⟨-a, BoundedContinuousFunction.ext (hs a ·)⟩)
    | zero => simp
    | add _ _ _ _ hi hj => rw [star_add]; exact Submodule.add_mem _ hi hj
    | smul c _ _ hi => rw [star_smul]; exact Submodule.smul_mem _ _ hi
  let B : StarSubalgebra ℂ (X →ᵇ ℂ) := { toSubalgebra := A, star_mem' := hstar }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := B) ?_ ?_
  · intro x y hxy
    obtain ⟨a, ha⟩ := sep x y hxy
    have hv : v a ∈ B := Algebra.subset_adjoin (show v a ∈ M from ⟨a, rfl⟩)
    use (v a).toContinuousMap
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨v a, hv, rfl⟩, ha⟩
  intro g hg
  have hmem := (hspan g).mp hg
  clear hg
  induction hmem using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    exact he a
  | zero => simp
  | add g h _ _ hg hh =>
    simp only [BoundedContinuousFunction.add_apply, integral_add (g.integrable μ) (h.integrable μ),
      integral_add (g.integrable ν) (h.integrable ν), hg, hh]
  | smul c g _ hg =>
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul, hg]

private noncomputable def mono (a : ℤ × ℤ) (z : Circle × Circle) : ℂ :=
  (z.1 : ℂ) ^ a.1 * (z.2 : ℂ) ^ a.2

private theorem mono_cont (a : ℤ × ℤ) : Continuous (mono a) :=
  ((continuous_subtype_val.comp continuous_fst).zpow₀ a.1 (fun _ => Or.inl (Circle.coe_ne_zero _))).mul
    ((continuous_subtype_val.comp continuous_snd).zpow₀ a.2 (fun _ => Or.inl (Circle.coe_ne_zero _)))

private theorem mono_zero (z : Circle × Circle) : mono 0 z = 1 := by simp [mono]

private theorem mono_mul (a b : ℤ × ℤ) (z : Circle × Circle) :
    mono (a+b) z = mono a z * mono b z := by
  simp only [mono, Prod.fst_add, Prod.snd_add, zpow_add₀ (Circle.coe_ne_zero _)]
  ring

private theorem mono_star (a : ℤ × ℤ) (z : Circle × Circle) :
    mono (-a) z = star (mono a z) := by
  let w := z.1 ^ a.1 * z.2 ^ a.2
  change mono (-a) z = star (w : ℂ)
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]
  simp [w, mono, zpow_neg, mul_comm]

private theorem mono_sep (x y : Circle × Circle) (h : x ≠ y) :
    ∃ a, mono a x ≠ mono a y := by
  by_contra! he
  exact h (Prod.ext (Circle.ext (by simpa [mono] using he (1,0)))
    (Circle.ext (by simpa [mono] using he (0,1))))

private noncomputable def testChar (l : ℤ) (a : ℕ) (z : Circle × Circle) : ℂ :=
  u2Char l a z.1 z.2

private theorem test_cont (l : ℤ) (a : ℕ) : Continuous (testChar l a) := by
  have hx : Continuous fun z : Circle × Circle => (z.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous fun z : Circle × Circle => (z.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  exact ((hx.mul hy).zpow₀ l (fun z => Or.inl (mul_ne_zero z.1.coe_ne_zero z.2.coe_ne_zero))).mul
    (continuous_finsetSum _ fun i _ => (hx.pow _).mul (hy.pow _))

private theorem strip_ends (l : ℤ) (a : ℕ) (z : Circle × Circle) :
    testChar l (a+2) z - testChar (l+1) a z =
      ((z.1 : ℂ) * z.2) ^ l * ((z.1 : ℂ) ^ (a+2) + (z.2 : ℂ) ^ (a+2)) := by
  let x := (z.1 : ℂ)
  let y := (z.2 : ℂ)
  have hmid : (∑ i ∈ Finset.range (a+1), x ^ (a+2-(i+1)) * y ^ (i+1)) =
      (x*y) * ∑ i ∈ Finset.range (a+1), x ^ (a-i) * y ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show a+2-(i+1) = a-i+1 by omega, pow_succ, pow_succ]
    ring
  unfold testChar u2Char
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hmid,
    zpow_add₀ (mul_ne_zero z.1.coe_ne_zero z.2.coe_ne_zero), zpow_one]
  simp only [x, y, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one]
  ring

private theorem symmetrize (b : ℤ × ℤ) : ∃ (l : ℤ) (a : ℕ), ∀ z : Circle × Circle,
    mono b z + mono b z.swap =
      ((z.1 : ℂ) * z.2) ^ l * ((z.1 : ℂ) ^ a + (z.2 : ℂ) ^ a) := by
  obtain ⟨m, n⟩ := b
  rcases le_total n m with h | h
  · refine ⟨n, (m - n).toNat, ?_⟩
    intro z
    have hm : m = n + ((m - n).toNat : ℤ) := by omega
    simp only [mono, Prod.fst_swap, Prod.snd_swap, mul_zpow]
    conv_lhs => rw [hm]
    rw [zpow_add₀ z.1.coe_ne_zero, zpow_add₀ z.2.coe_ne_zero, zpow_natCast, zpow_natCast]
    ring
  · refine ⟨m, (n - m).toNat, ?_⟩
    intro z
    have hn : n = m + ((n - m).toNat : ℤ) := by omega
    simp only [mono, Prod.fst_swap, Prod.snd_swap, mul_zpow]
    conv_lhs => rw [hn]
    rw [zpow_add₀ z.1.coe_ne_zero, zpow_add₀ z.2.coe_ne_zero, zpow_natCast, zpow_natCast]
    ring

section Weighted

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]
  (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (p : X → Circle × Circle) (w : X → ℂ)

private theorem char_pair (hp : Continuous p) (hw : Continuous w)
    (h : ∀ l a, ∫ x, testChar l a (p x) * w x ∂μ = ∫ x, testChar l a (p x) * w x ∂ν)
    (b : ℤ × ℤ) :
    ∫ x, (mono b (p x) + mono b (p x).swap) * w x ∂μ =
    ∫ x, (mono b (p x) + mono b (p x).swap) * w x ∂ν := by
  obtain ⟨l, a, ha⟩ := symmetrize b
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] (l a) :
      Integrable (fun x => testChar l a (p x) * w x) ρ :=
    (((test_cont l a).comp hp).mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  match a with
  | 0 =>
    have h0 (x : X) : (mono b (p x) + mono b (p x).swap) * w x =
        testChar l 0 (p x) * w x + testChar l 0 (p x) * w x := by
      rw [ha]
      simp [testChar, u2Char, mul_add, add_mul]
    simp only [h0, integral_add (hi μ l 0) (hi μ l 0), integral_add (hi ν l 0) (hi ν l 0), h]
  | 1 =>
    have h1 (x : X) : mono b (p x) + mono b (p x).swap = testChar l 1 (p x) := by
      rw [ha]
      simp [testChar, u2Char, Finset.sum_range_succ]
    simp only [h1, h]
  | a + 2 =>
    have h2 (x : X) : (mono b (p x) + mono b (p x).swap) * w x =
        testChar l (a+2) (p x) * w x - testChar (l+1) a (p x) * w x := by
      rw [ha, ← strip_ends, sub_mul]
    simp only [h2, integral_sub (hi μ l (a+2)) (hi μ (l+1) a),
      integral_sub (hi ν l (a+2)) (hi ν (l+1) a), h]

private theorem swap_integral (hp : Continuous p) (hw : Continuous w)
    (s : X → X) (hs : Continuous s) (hμ : μ.map s = μ)
    (ps : ∀ x, p (s x) = (p x).swap) (ws : ∀ x, w (s x) = w x) (b : ℤ × ℤ) :
    ∫ x, (mono b (p x) + mono b (p x).swap) * w x ∂μ =
      2 * ∫ x, mono b (p x) * w x ∂μ := by
  have hc : Continuous fun x => mono b (p x) * w x := ((mono_cont b).comp hp).mul hw
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hi' := (hc.comp hs).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hm := integral_map (μ := μ) hs.measurable.aemeasurable
    (hc.aestronglyMeasurable (μ := μ.map s))
  rw [hμ] at hm
  change Integrable (fun x => mono b (p (s x)) * w (s x)) μ at hi'
  simp only [ps, ws] at hi' hm
  simp only [add_mul, integral_add hi hi', ← hm, two_mul]

private theorem recover_moments (hp : Continuous p) (hw : Continuous w)
    (s : X → X) (hs : Continuous s) (hμ : μ.map s = μ) (hν : ν.map s = ν)
    (ps : ∀ x, p (s x) = (p x).swap) (ws : ∀ x, w (s x) = w x)
    (h : ∀ l a, ∫ x, testChar l a (p x) * w x ∂μ = ∫ x, testChar l a (p x) * w x ∂ν)
    (b : ℤ × ℤ) :
    ∫ x, mono b (p x) * w x ∂μ = ∫ x, mono b (p x) * w x ∂ν := by
  have he := char_pair μ ν p w hp hw h b
  rw [swap_integral μ p w hp hw s hs hμ ps ws,
    swap_integral ν p w hp hw s hs hν ps ws] at he
  exact mul_left_cancel₀ two_ne_zero he

end Weighted

/-- Symmetry converts character integrals into every Laurent moment, and the Laurent
monomials separate points of the ordered eigenvalue torus. -/
theorem sec8_2_class_law_unique_proof (μ ν : Measure (Circle × Circle)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ.map Prod.swap = μ) (hν : ν.map Prod.swap = ν)
    (h : ∀ (l : ℤ) (a : ℕ),
      ∫ z, u2Char l a (z.1 : ℂ) (z.2 : ℂ) ∂μ = ∫ z, u2Char l a (z.1 : ℂ) (z.2 : ℂ) ∂ν) :
    μ = ν := by
  apply torus_ext μ ν mono mono_cont mono_zero mono_mul mono_star mono_sep
  intro b
  have hm := recover_moments μ ν id (fun _ => 1) continuous_id continuous_const
    Prod.swap continuous_swap hμ hν (fun _ => rfl) (fun _ => rfl)
    (fun l a => by simpa [testChar] using h l a) b
  simpa using hm

private noncomputable def jointMono (b : (ℤ × ℤ) × (ℤ × ℤ))
    (z : (Circle × Circle) × (Circle × Circle)) : ℂ :=
  mono b.1 z.1 * mono b.2 z.2

private theorem joint_sep (x y : (Circle × Circle) × (Circle × Circle)) (h : x ≠ y) :
    ∃ b, jointMono b x ≠ jointMono b y := by
  by_cases h₁ : x.1 = y.1
  · obtain ⟨a, ha⟩ := mono_sep x.2 y.2 (fun e => h (Prod.ext h₁ e))
    exact ⟨(0, a), by simpa [jointMono, mono_zero] using ha⟩
  obtain ⟨a, ha⟩ := mono_sep x.1 y.1 h₁
  exact ⟨(a, 0), by simpa [jointMono, mono_zero] using ha⟩

/-- Apply the weighted single-class argument to the two coordinates in turn. -/
theorem sec8_2_joint_class_law_unique_proof (μ ν : Measure ((Circle × Circle) × (Circle × Circle)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ₁ : μ.map (Prod.map Prod.swap id) = μ) (hμ₂ : μ.map (Prod.map id Prod.swap) = μ)
    (hν₁ : ν.map (Prod.map Prod.swap id) = ν) (hν₂ : ν.map (Prod.map id Prod.swap) = ν)
    (h : ∀ (l₁ l₂ : ℤ) (a₁ a₂ : ℕ),
      ∫ z, u2Char l₁ a₁ (z.1.1 : ℂ) (z.1.2 : ℂ) * u2Char l₂ a₂ (z.2.1 : ℂ) (z.2.2 : ℂ) ∂μ =
        ∫ z, u2Char l₁ a₁ (z.1.1 : ℂ) (z.1.2 : ℂ) * u2Char l₂ a₂ (z.2.1 : ℂ) (z.2.2 : ℂ) ∂ν) :
    μ = ν := by
  refine torus_ext μ ν jointMono
    (fun b => ((mono_cont b.1).comp continuous_fst).mul ((mono_cont b.2).comp continuous_snd))
    (fun x => by simp [jointMono, mono_zero])
    (fun a b x => by simp only [jointMono, Prod.fst_add, Prod.snd_add, mono_mul]; ring)
    (fun a x => by simp [jointMono, mono_star])
    joint_sep ?_
  rintro ⟨a, b⟩
  have first (l : ℤ) (k : ℕ) :=
    recover_moments μ ν Prod.fst (fun z => testChar l k z.2) continuous_fst
      ((test_cont l k).comp continuous_snd) (Prod.map Prod.swap id) (by fun_prop)
      hμ₁ hν₁ (fun _ => rfl) (fun _ => rfl) (fun i j => h i l j k) a
  have second := recover_moments μ ν Prod.snd (fun z => mono a z.1) continuous_snd
    ((mono_cont a).comp continuous_fst) (Prod.map id Prod.swap) (by fun_prop)
    hμ₂ hν₂ (fun _ => rfl) (fun _ => rfl)
    (fun l k => by simpa only [mul_comm] using first l k) b
  simpa only [jointMono, mul_comm] using second

end SymPowCM
