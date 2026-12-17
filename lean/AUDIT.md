# Kernel axiom audit

Lean reported dependencies for 37 distinct declarations in 37 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 22.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SymPowCM.lem4_2_even_copies` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.lem4_2_quadratic_copies` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.lem6_4_index_formula` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.lem6_4_index_unit` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec1_3_same_parity_twist` | 6 | `Quot.sound`, `propext` |
| `SymPowCM.sec1_3_twist_forces_parity` | 7 | `Quot.sound`, `propext` |
| `SymPowCM.sec2_2_example` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec2_2_full_list` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec2_2_reflection` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec2_2_tau_half` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec3_2_alternating_sign` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec3_2_induced_form` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec3_2_omega_translates` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec3_4_twelfth_power` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec3_5_normal_order` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec4_2_commutator` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec4_2_legendre_invariants` | 25 | `Quot.sound`, `propext` |
| `SymPowCM.sec4_2_legendre_valuations` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec4_2_minus_one_square` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec4_2_trace_zero` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec5_2_sylow_core` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec5_2_sylow_index_odd` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec5_3_clean_block` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec5_3_tower_cut` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec6_2_string_relations` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec6_6_dominance_parts` | 47 | `Quot.sound`, `propext` |
| `SymPowCM.sec6_6_parabolic_criterion` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec6_6_saturation` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec7_1_sym_det` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec7_2_tempered_recovery` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_class_law_convergence` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_class_law_unique` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_joint_class_law_convergence` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_joint_class_law_unique` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_sato_tate_moments` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.sec8_2_sign_parity` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `SymPowCM.thmC_power_bound` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
