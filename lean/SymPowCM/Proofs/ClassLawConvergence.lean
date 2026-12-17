-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Group.Circle
import SymPowCM.Proofs.ClassLaws

/-! The last weak-convergence step for the single and joint class laws.
The inputs are convergence of the character averages, with swap invariance of
the ordered eigenvalues. No independence of the determinants is required. -/
public section
open MeasureTheory Filter Topology

namespace SymPowCM

section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X]
  {ι : Type*} {F : Filter ι} {μ : ι → ProbabilityMeasure X} {ρ : ProbabilityMeasure X}

omit [CompactSpace X] in
private theorem cluster_swap (hρ : MapClusterPt ρ F μ) (s : X → X) (hs : Continuous s)
    (hμ : ∀ i, (μ i : Measure X).map s = μ i) : (ρ : Measure X).map s = ρ := by
  have h : ρ.map s = ρ :=
    (isClosed_eq (ProbabilityMeasure.continuous_map hs) continuous_id).mem_of_mapClusterPt
      hρ (Eventually.of_forall fun i => ProbabilityMeasure.toMeasure_injective (hμ i))
  exact congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) h

private theorem cluster_moment (hρ : MapClusterPt ρ F μ) (f : X → ℂ)
    (hf : Continuous f) {c : ℂ}
    (h : Tendsto (fun i => ∫ z, f z ∂(μ i : Measure X)) F (𝓝 c)) :
    ∫ z, f z ∂(ρ : Measure X) = c := by
  let g := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : C(X, ℂ))
  have hc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 ρ)) g
  exact eq_of_nhds_neBot ((hρ.tendsto_comp hc).clusterPt.mono h)

end

private theorem char_continuous (l : ℤ) (a : ℕ) :
    Continuous (fun z : Circle × Circle => u2Char l a z.1 z.2) := by
  have hx : Continuous fun z : Circle × Circle => (z.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous fun z : Circle × Circle => (z.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  exact ((hx.mul hy).zpow₀ l (fun z => Or.inl (mul_ne_zero z.1.coe_ne_zero z.2.coe_ne_zero))).mul
    (continuous_finsetSum _ fun i _ => (hx.pow _).mul (hy.pow _))

/-- Weak convergence of the class law from convergence of all single-character averages. -/
theorem sec8_2_class_law_convergence_proof {ι : Type*} (F : Filter ι)
    (μ : ι → ProbabilityMeasure (Circle × Circle)) (ν : ProbabilityMeasure (Circle × Circle))
    (hμ : ∀ i, (μ i : Measure (Circle × Circle)).map Prod.swap = μ i)
    (hν : (ν : Measure (Circle × Circle)).map Prod.swap = ν)
    (h : ∀ (l : ℤ) (a : ℕ), Tendsto
      (fun i => ∫ z : Circle × Circle, u2Char l a z.1 z.2 ∂(μ i : Measure (Circle × Circle))) F
      (𝓝 (∫ z : Circle × Circle, u2Char l a z.1 z.2 ∂(ν : Measure (Circle × Circle))))) :
    Tendsto μ F (𝓝 ν) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun ρ hρ => ProbabilityMeasure.toMeasure_injective ?_
  exact sec8_2_class_law_unique_proof _ _ (cluster_swap hρ _ continuous_swap hμ) hν
    fun l a => cluster_moment hρ _ (char_continuous l a) (h l a)

/-- Weak convergence of the joint law from all mixed character averages. -/
theorem sec8_2_joint_class_law_convergence_proof {ι : Type*} (F : Filter ι)
    (μ : ι → ProbabilityMeasure ((Circle × Circle) × (Circle × Circle)))
    (ν : ProbabilityMeasure ((Circle × Circle) × (Circle × Circle)))
    (hμ₁ : ∀ i, (μ i : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map Prod.swap id) = μ i)
    (hμ₂ : ∀ i, (μ i : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map id Prod.swap) = μ i)
    (hν₁ : (ν : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map Prod.swap id) = ν)
    (hν₂ : (ν : Measure ((Circle × Circle) × (Circle × Circle))).map (Prod.map id Prod.swap) = ν)
    (h : ∀ (l₁ l₂ : ℤ) (a₁ a₂ : ℕ), Tendsto
      (fun i => ∫ z : (Circle × Circle) × (Circle × Circle),
        u2Char l₁ a₁ z.1.1 z.1.2 * u2Char l₂ a₂ z.2.1 z.2.2
          ∂(μ i : Measure ((Circle × Circle) × (Circle × Circle)))) F
      (𝓝 (∫ z : (Circle × Circle) × (Circle × Circle),
        u2Char l₁ a₁ z.1.1 z.1.2 * u2Char l₂ a₂ z.2.1 z.2.2
          ∂(ν : Measure ((Circle × Circle) × (Circle × Circle)))))) :
    Tendsto μ F (𝓝 ν) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun ρ hρ => ProbabilityMeasure.toMeasure_injective ?_
  refine sec8_2_joint_class_law_unique_proof _ _
    (cluster_swap hρ _ (by fun_prop) hμ₁) (cluster_swap hρ _ (by fun_prop) hμ₂) hν₁ hν₂ ?_
  intro l₁ l₂ a₁ a₂
  exact cluster_moment hρ _ (((char_continuous l₁ a₁).comp continuous_fst).mul
    ((char_continuous l₂ a₂).comp continuous_snd)) (h l₁ l₂ a₁ a₂)

end SymPowCM
