-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Data.Nat.Prime.Factorial

/-! The specialization degree and the normal closure of the odd-degree field. -/

public section

namespace SymPowCM

theorem sec3_5_normal_order_proof (h : ℕ) (hh : 5 ≤ h) (N : Subgroup (Equiv.Perm (Fin h)))
    (hN : N.Normal) (hne : N ≠ ⊥) :
    Nat.card (alternatingGroup (Fin h)) ≤ Nat.card N :=
  Subgroup.card_le_of_le
    (Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hh)
      (N.nontrivial_iff_ne_bot.mpr hne))

theorem sec5_2_sylow_index_odd_proof (h : ℕ) (H : Sylow 2 (Equiv.Perm (Fin h))) :
    Odd (H : Subgroup (Equiv.Perm (Fin h))).index :=
  Nat.not_even_iff_odd.mp fun he => H.not_dvd_index he.two_dvd

theorem sec5_2_sylow_core_proof (h : ℕ) (hh : 5 ≤ h) (H : Sylow 2 (Equiv.Perm (Fin h))) :
    (H : Subgroup (Equiv.Perm (Fin h))).normalCore = ⊥ := by
  by_contra hne
  have hle := Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hh)
    (Subgroup.nontrivial_iff_ne_bot _ |>.mpr hne)
  have htwo := H.isPGroup'.to_le (hle.trans H.toSubgroup.normalCore_le)
  obtain ⟨n, hn⟩ := htwo.exists_card_eq
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have he : 2 ^ (n + 1) = h.factorial := by
    rw [pow_succ', ← hn, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have hthree : 3 ∣ 2 ^ (n + 1) := he.symm ▸ Nat.prime_three.dvd_factorial.mpr (by omega)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hthree)

end SymPowCM
