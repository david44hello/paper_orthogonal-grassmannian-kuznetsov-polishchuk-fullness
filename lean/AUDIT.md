# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 24.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KPOrth.block_param_identities` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.cor_5_7_twist_inclusion` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.eq_2_6_top_union` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.eq_2_7_top_twist` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.eq_3_4_purity_margin` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.lemma_2_3_chirality` | 9 | `Quot.sound`, `propext` |
| `KPOrth.lemma_3_1_collision` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.lemma_3_4_bbw_core` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.lemma_5_4_weight_bounds` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.prop_4_2_twist_inclusions` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.prop_5_1_no_invariant_two_form` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.sec_2_3_relative_chirality` | 10 | `Quot.sound`, `propext` |
| `KPOrth.sec_2_4_two_a_bounds` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.sec_4_3_wt_bounds` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.sec_6_twist_closed` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_1_1_top_tail_margin` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_1_2_final_step` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_4_1_2_endpoints` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_4_1_3_boundary_sort` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_4_1_3_collision` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_5_6_case1` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_5_6_case2_range` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_5_6_elimination` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_5_6_koszul_params` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `KPOrth.thm_5_6_lyapunov` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
