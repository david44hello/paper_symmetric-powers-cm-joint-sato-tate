-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! The field cut in the universal tower and the uniform choice of unramified markers. -/
public section

namespace SymPowCM

open IntermediateField

/-- If the other normal fields generate Y, the intersection on the left can be used
as a smaller ground without losing the compositum with J. No normality of X is needed. -/
theorem sec5_3_tower_cut_proof {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (Y J X : IntermediateField F L)
    [IsGalois F Y] (hX : X ≤ Y ⊔ J) : (Y ⊓ (X ⊔ J)) ⊔ J = X ⊔ J := by
  have below := fixingSubgroup_le hX
  rw [fixingSubgroup_sup] at below
  have hsub : (Y ⊓ (X ⊔ J)).fixingSubgroup = Y.fixingSubgroup ⊔ (X ⊔ J).fixingSubgroup :=
    IsGalois.intermediateFieldEquivSubgroup.map_inf Y (X ⊔ J)
  apply IsGalois.intermediateFieldEquivSubgroup.injective
  change ((Y ⊓ (X ⊔ J)) ⊔ J).fixingSubgroup = (X ⊔ J).fixingSubgroup
  rw [fixingSubgroup_sup, hsub, fixingSubgroup_sup]
  refine le_antisymm ?_ (le_inf le_sup_right inf_le_right)
  rintro g ⟨hg, hgJ⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  have huJ : u ∈ J.fixingSubgroup := by
    simpa using J.fixingSubgroup.mul_mem hgJ (J.fixingSubgroup.inv_mem hv.2)
  exact ⟨X.fixingSubgroup.mul_mem (below ⟨hu, huJ⟩) hv.1, hgJ⟩

/-- More disjoint blocks than ramified primes ensure a surviving block,
independently of the number of primes in each block. -/
theorem sec5_3_clean_block_proof {P : Type*} {b : ℕ} (bad : Finset P)
    (blocks : Fin (b + 1) → Finset P) (hbad : bad.card ≤ b)
    (hd : Pairwise (Function.onFun Disjoint blocks)) :
    ∃ i, Disjoint (blocks i) bad := by
  classical
  by_contra! h
  have hit (i) : ∃ p : ↥bad, p.val ∈ blocks i := by
    obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp (h i)
    exact ⟨⟨p, hp'⟩, hp⟩
  choose pick hpick using hit
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick (by simpa using hbad)
  exact Finset.disjoint_left.mp (hd hij) (hpick i) (heq.symm ▸ hpick j)

end SymPowCM
