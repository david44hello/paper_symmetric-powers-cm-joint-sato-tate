-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Intersection matrices for one distinguished column and singleton columns. -/
public section

namespace SymPowCM

open Finset

/-- The first column of size j and all remaining singleton columns can be
distributed with at most one entry per cell precisely when j does not exceed
the number of rows. -/
theorem sec6_6_parabolic_criterion_proof {ι : Type*} [Fintype ι] (b : ι → ℕ)
    (hb : ∀ i, 0 < b i) (j : ℕ) :
    (∃ (x : ι → ℕ) (y : ι → Fin ((∑ i, b i) - j) → ℕ),
      (∀ i, x i ≤ 1) ∧ (∀ i t, y i t ≤ 1) ∧ (∑ i, x i) = j ∧
      (∀ t, (∑ i, y i t) = 1) ∧ (∀ i, x i + (∑ t, y i t) = b i)) ↔
      j ≤ Fintype.card ι := by
  classical
  constructor
  · rintro ⟨x, _, hx, _, rfl, _, _⟩
    simpa using (sum_le_sum (s := univ) (fun i _ => hx i))
  intro hj
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hj)
  let x : ι → ℕ := fun i => if i ∈ s then 1 else 0
  have hx (i) : x i ≤ 1 := by unfold x; split <;> omega
  have hxsum : (∑ i, x i) = j := by
    simp [x, hs]
  let c : ι → ℕ := fun i => b i - x i
  have hc (i) : x i + c i = b i := Nat.add_sub_of_le ((hx i).trans (hb i))
  have hcard : Fintype.card (Σ i, Fin (c i)) = (∑ i, b i) - j := by
    have ht : j + (∑ i, c i) = ∑ i, b i := by
      rw [← hxsum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hc i)
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let y := fun (i : ι) (t : Fin ((∑ i, b i) - j)) => if (e t).1 = i then 1 else 0
  refine ⟨x, y, hx, ?_, hxsum, ?_, ?_⟩
  · intro i t
    unfold y
    split <;> omega
  · intro t
    simp [y]
  · intro i
    have hrow : (∑ t, y i t) = c i := by
      rw [Fintype.sum_equiv e (y i) (fun z => if z.1 = i then 1 else 0) (fun _ => rfl)]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [hrow, hc]

/-- A lower bound on the whole string count forces every individual upper bound
to be attained, even when the conjugate constituents have unequal counts. -/
theorem sec6_6_saturation_proof {ι : Type*} [Fintype ι] (aut gal : ι → ℕ)
    (h : ∀ i, aut i ≤ gal i) (ht : (∑ i, gal i) ≤ ∑ i, aut i) :
    ∀ i, aut i = gal i := by
  have heq := le_antisymm (sum_le_sum (s := univ) (fun i _ => h i)) ht
  exact fun i => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp heq i (mem_univ _)

/-- Equal totals and dominance force the comparison of numbers of blocks. -/
theorem sec6_6_dominance_parts_proof (l₁ l₂ : List ℕ) (hpos : ∀ x ∈ l₂, 0 < x)
    (hdom : ∀ t, (l₁.take t).sum ≤ (l₂.take t).sum) (htot : l₁.sum = l₂.sum) :
    l₂.length ≤ l₁.length := by
  have h := hdom l₁.length
  rw [List.take_length, htot] at h
  have hsum := congrArg List.sum (List.take_append_drop l₁.length l₂)
  rw [List.sum_append] at hsum
  have hz : l₂.drop l₁.length = [] := by
    cases he : l₂.drop l₁.length with
    | nil => rfl
    | cons x xs =>
      have hx := hpos x (List.mem_of_mem_drop (by rw [he]; simp))
      rw [he, List.sum_cons] at hsum
      omega
  simpa [Nat.sub_eq_zero_iff_le] using congrArg List.length hz

end SymPowCM
