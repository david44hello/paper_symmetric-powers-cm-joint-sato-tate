-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SymPowCM.Defs
import Mathlib.Tactic.Ring

/-! Consecutive weights with varying gaps, counted with multiplicity. -/

public section

namespace SymPowCM

open Multiset

private theorem range_blocks (q n : ℕ) :
    (range q).bind (fun j => (range n).map (fun i => j * n + i)) = range (q * n) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [range_succ, cons_bind, ih, Nat.succ_mul, range_add, add_comm]

private theorem tile_nat (q n m : ℕ) :
    ((range q).bind fun j => (range m).bind fun b =>
      (range n).map fun i => j * n * m + b + i * m) = range (q * n * m) := by
  rw [← range_blocks (q * n) m, ← range_blocks q n, bind_assoc]
  refine bind_congr fun j _ => ?_
  rw [bind_map_comm, bind_map]
  refine bind_congr fun i _ => map_congr rfl fun b _ => ?_
  ring

private theorem reverse_range (n : ℕ) :
    (range n).map (fun i => n - 1 - i) = range n := by
  have inj : ∀ x ∈ range n, ∀ y ∈ range n, n - 1 - x = n - 1 - y → x = y := by
    simp only [mem_range]
    intros
    omega
  apply ((nodup_range n).map_on inj).ext (nodup_range n) |>.mpr
  intro i
  simp only [mem_map, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  intro hi
  exact ⟨n - 1 - i, by omega, by omega⟩

theorem sec2_2_tau_half_proof (a d m : ℕ) (h : ℤ) (_hm : 0 < m) (hmd : m ∣ d) :
    tauLabels a d m h = (Multiset.range (d * (a + 1))).map fun x : ℕ => (x : ℤ) := by
  have hr : d * (a + 1) = d / m * (a + 1) * m := by
    rw [Nat.mul_right_comm, Nat.div_mul_cancel hmd]
  rw [hr, ← tile_nat, tauLabels, map_bind]
  refine bind_congr fun j _ => ?_
  rw [map_bind]
  refine bind_congr fun b _ => ?_
  rw [symLabels, map_map, map_map]
  refine map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, liftShift]
  push_cast
  ring

theorem sec2_2_reflection_proof (a d m m' : ℕ) (h h' w : ℤ)
    (hm' : m' = m) (hpur : h + h' + m = w) :
    conjLabels a d m m' h h' w =
      (tauLabels a d m h).map fun x => ((2 * d * (a + 1) : ℕ) : ℤ) - 1 - x := by
  subst m' w
  rw [conjLabels, tauLabels, map_bind]
  refine bind_congr fun j _ => ?_
  rw [map_bind]
  refine bind_congr fun b _ => ?_
  simp only [symLabels, map_map, Function.comp_apply]
  conv_lhs => arg 2; rw [← reverse_range (a+1)]
  rw [map_map]
  refine map_congr rfl fun i hi => ?_
  have hia := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Function.comp_apply, Nat.add_sub_cancel, Int.natCast_sub hia]
  ring

private theorem reflect_interval (n : ℕ) :
    (range n).map (fun k : ℕ => ((n + n : ℕ) : ℤ) - 1 - k) =
      ((range n).map (n + ·)).map (fun k : ℕ => (k : ℤ)) := by
  rw [map_map]
  conv_rhs => arg 2; rw [← reverse_range n]
  rw [map_map]
  refine map_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  simp only [Function.comp_apply]
  omega

theorem sec2_2_full_list_proof (a d m m' : ℕ) (h h' w : ℤ) (hm : 0 < m) (hmd : m ∣ d)
    (hm' : m' = m) (hpur : h + h' + m = w) :
    inducedLabels a d m m' h h' w =
      (Multiset.range (2 * d * (a + 1))).map fun x : ℕ => (x : ℤ) := by
  rw [inducedLabels, sec2_2_reflection_proof _ _ _ _ _ _ _ hm' hpur,
    sec2_2_tau_half_proof _ _ _ _ hm hmd, map_map, two_mul, Nat.add_mul,
    range_add, map_add]
  exact congrArg (_ + ·) (reflect_interval (d * (a + 1)))

theorem sec2_2_example_proof :
    ((Multiset.range (6 / 3)).bind fun j => (Multiset.range 3).map fun b => j * (2 + 1) * 3 + b)
        = {0, 1, 2, 9, 10, 11} ∧
      ((Multiset.range (6 / 3)).bind fun j => (Multiset.range 3).bind fun b =>
          (Multiset.range (2 + 1)).map fun i => j * (2 + 1) * 3 + b + i * 3)
        = Multiset.range 18 := by
  exact ⟨by decide, tile_nat 2 3 3⟩

end SymPowCM
