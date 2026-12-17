-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Recovery of string lengths and unitary types including multiplicity. -/
public section

namespace SymPowCM

open Multiset

variable {T : Type*}

private theorem top_mem {s : T × ℕ × ℝ} {A : Multiset (T × ℕ × ℝ)} (hs : s ∈ A) :
    (s.1, 2 * s.2.2 + (s.2.1 : ℝ)) ∈ A.bind stringWeights := by
  refine mem_bind.mpr ⟨s, hs, mem_map.mpr ⟨0, ?_, ?_⟩⟩
  · exact Multiset.mem_range.mpr (Nat.zero_lt_succ _)
  · simp

private theorem centered_of_top {s : T × ℕ × ℝ} {B : Multiset (T × ℕ × ℝ)}
    (hb : ∀ t ∈ B, t.2.2 = 0) (hs : -1 < 2 * s.2.2 ∧ 2 * s.2.2 < 1)
    (ht : (s.1, 2 * s.2.2 + (s.2.1 : ℝ)) ∈ B.bind stringWeights) :
    s.2.2 = 0 ∧ ∃ t ∈ B, s.2.1 ≤ t.2.1 := by
  obtain ⟨t, ht, hmem⟩ := mem_bind.mp ht
  obtain ⟨i, _, hi⟩ := mem_map.mp hmem
  have he : 2 * t.2.2 + (t.2.1 : ℝ) - 2 * i = 2 * s.2.2 + s.2.1 := congrArg Prod.snd hi
  rw [hb t ht] at he
  have hnat : t.2.1 = s.2.1 + 2 * i := by
    rcases lt_trichotomy t.2.1 (s.2.1 + 2 * i) with h | h | h
    · have hn : (t.2.1 : ℝ) + 1 ≤ s.2.1 + 2 * (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [hs.1]
    · exact h
    · have hn : (s.2.1 : ℝ) + 2 * i + 1 ≤ t.2.1 := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [hs.2]
  have hr : (t.2.1 : ℝ) = s.2.1 + 2 * (i : ℝ) := by exact_mod_cast hnat
  exact ⟨by linarith, t, ht, by omega⟩

/-- A generic unitary parameter with tempered support has the original strings,
including every multiplicity of every type. -/
theorem sec7_2_tempered_recovery_proof {T : Type*} (A B : Multiset (T × ℕ × ℝ))
    (ha : ∀ s ∈ A, -1 < 2 * s.2.2 ∧ 2 * s.2.2 < 1)
    (hb : ∀ t ∈ B, t.2.2 = 0)
    (heq : A.bind stringWeights = B.bind stringWeights) : A = B := by
  induction B using Multiset.strongInductionOn generalizing A with
  | _ B ih =>
    have hmatch := fun s hs => centered_of_top hb (ha s hs) (heq ▸ top_mem hs)
    by_cases hzero : B = 0
    · rw [hzero]
      by_contra hA
      obtain ⟨s, hs⟩ := exists_mem_of_ne_zero hA
      obtain ⟨t, ht, _⟩ := (hmatch s hs).2
      simp [hzero] at ht
    obtain ⟨u, hu, hmax⟩ := Multiset.exists_max_image (fun t : T × ℕ × ℝ => t.2.1) hzero
    have htop := top_mem hu
    rw [← heq] at htop
    obtain ⟨s, hs, hm⟩ := mem_bind.mp htop
    obtain ⟨i, _, hi⟩ := mem_map.mp hm
    obtain ⟨hcenter, t, ht, hst⟩ := hmatch s hs
    have hsu : (s.2.1 : ℝ) ≤ u.2.1 := by exact_mod_cast hst.trans (hmax t ht)
    have he : 2 * s.2.2 + (s.2.1 : ℝ) - 2 * i = 2 * u.2.2 + u.2.1 := congrArg Prod.snd hi
    have hlen : (s.2.1 : ℝ) = u.2.1 := by
      rw [hcenter, hb u hu] at he
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hsame : s = u := Prod.ext (show s.1 = u.1 from congrArg (fun z : T × ℝ => z.1) hi)
      (Prod.ext (by exact_mod_cast hlen) (hcenter.trans (hb u hu).symm))
    obtain ⟨A', rfl⟩ := exists_cons_of_mem (show u ∈ A from hsame ▸ hs)
    obtain ⟨B', rfl⟩ := exists_cons_of_mem hu
    rw [cons_bind, cons_bind] at heq
    exact congrArg (Multiset.cons u) (ih B' (lt_cons_self _ _) A'
      (fun x hx => ha x (mem_cons_of_mem hx))
      (fun x hx => hb x (mem_cons_of_mem hx)) (add_left_cancel heq))

end SymPowCM
