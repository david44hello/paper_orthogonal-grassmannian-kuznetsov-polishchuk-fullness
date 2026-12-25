-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth

@[expose] public section

-- Foundations (Triangulated): Triangulated SOD, Mutations & Lefschetz
#print axioms KPOrth.Triangulated.leftMutationObj_mem_rightOrthogonal
#print axioms KPOrth.Triangulated.rightMutationObj_mem_leftOrthogonal
#print axioms KPOrth.Triangulated.rightMutation_leftMutation_iso
#print axioms KPOrth.Triangulated.leftMutation_rightMutation_iso
#print axioms KPOrth.Triangulated.inducedPolarizationObj_mem_rightOrthogonal
#print axioms KPOrth.Triangulated.ratSingle0_isExceptional

-- Foundations (Bundles): Glued Vector Bundles, Coherent Sheaves & Derived Functors
#print axioms KPOrth.Bundles.CocycleData.toPresheafOfModules_isSheaf
#print axioms KPOrth.Bundles.CocycleData.gluedVectorBundle_locallyFree
#print axioms KPOrth.Bundles.O_SpecQ_coherent
#print axioms KPOrth.Bundles.trivialBundle_SpecQ_rank2_locallyFree

-- Foundations (Group Schemes): Affine Group Schemes, Equivariant Modules & Associated Bundles
#print axioms KPOrth.GroupScheme.AlgebraicRep.eval_convOne
#print axioms KPOrth.GroupScheme.AlgebraicRep.eval_convMul
#print axioms KPOrth.GroupScheme.PrincipalBundle.assocVectorBundle_locallyFree
#print axioms KPOrth.GroupScheme.homogeneousVectorBundle_locallyFree
#print axioms KPOrth.GroupScheme.Gm_assocBundle_SpecQ_locallyFree

-- Geometry (OGr): Orthogonal Grassmannian & Global Tautological Exact Sequences (2.1)
#print axioms KPOrth.OGr.overlapTripleMor_cocycle
#print axioms KPOrth.OGr.chartSectionMatrix_overlap_law
#print axioms KPOrth.OGr.tautSubbundle_locallyFree
#print axioms KPOrth.OGr.pluckerLineBundle_locallyFree
#print axioms KPOrth.OGr.tautSubbundleIncl_comp_tautPerpProj
#print axioms KPOrth.OGr.OGr27_global_points_distinct
#print axioms KPOrth.OGr.OGr27_U2_locallyFree
#print axioms KPOrth.OGr.OGr27_OH2_locallyFree

-- Geometry (OFl): Partial Orthogonal Flag Scheme & Global Projections p, q
#print axioms KPOrth.OFl.flagOverlapTripleMor_cocycle
#print axioms KPOrth.OFl.flagPullbackSmallBundle_locallyFree
#print axioms KPOrth.OFl.flagPullbackLargeBundle_locallyFree
#print axioms KPOrth.OFl.OFl12_7_origin_proj_large

-- Geometry (Spin): Affine Spin / SO / SL Group Schemes, Spinor Reps & KP Block Weights
#print axioms KPOrth.Spin.isHopfIdeal_span
#print axioms KPOrth.Spin.soIdeal_isHopfIdeal
#print axioms KPOrth.Spin.spinIntertwineIdeal_isHopfIdeal
#print axioms KPOrth.Spin.homogeneousSpinorBundle_locallyFree
#print axioms KPOrth.Spin.g5_spinor_norm
#print axioms KPOrth.Spin.spinorD2_vacuum_check
#print axioms KPOrth.Spin.spinorWeight_OGr27_in_B_half

-- Purity (Bundle Ops & Subgroups): Exterior Power Bundles (Cauchy-Binet), Parabolic/Levi Hopf Subgroups & Filtrations
#print axioms KPOrth.Bundles.compoundMatrix_mul
#print axioms KPOrth.Bundles.CocycleData.wedgeBundle_locallyFree
#print axioms KPOrth.Bundles.OGr27_wedge2_U2_locallyFree
#print axioms KPOrth.Spin.parabolicIdeal_isHopfIdeal
#print axioms KPOrth.Spin.leviIdeal_isHopfIdeal
#print axioms KPOrth.Triangulated.triangulatedSpan_of_filtration
#print axioms KPOrth.Triangulated.triangulatedSpan_of_filtration_except_one
#print axioms KPOrth.Bundles.homology_isZero_of_distTriang
#print axioms KPOrth.Bundles.homology0_shortExact_of_distTriang
#print axioms KPOrth.Bundles.isPureVectorBundle_of_locallySplit_distTriang

-- Purity (Clifford Witt Involution): Clifford Witt-Embedding Involution & Chirality Duality (Prop 2.4(2)-(3), Lem 2.3(2))
#print axioms KPOrth.Clifford.wittF_sq
#print axioms KPOrth.Clifford.wittF_comm_even
#print axioms KPOrth.Clifford.extAdF_even_wedge
#print axioms KPOrth.Clifford.extAdF_odd_wedge_f
#print axioms KPOrth.Clifford.projPlus_idem
#print axioms KPOrth.Clifford.projMinus_idem
#print axioms KPOrth.Clifford.projPlus_comp_projMinus
#print axioms KPOrth.Clifford.chirality_dual_cancel
#print axioms KPOrth.Clifford.chirality_ambient_residual
#print axioms KPOrth.Clifford.spinWeight_chirality_cancel
#print axioms KPOrth.Clifford.g5_commutes_with_wittF

-- Purity (BBW Combinatorics): Type-A & Orthogonal BBW Engine, Purity Margin (3.4), Lem 3.1/3.4 & Thm 4.1
#print axioms KPOrth.BBW.glBBW_of_antitone
#print axioms KPOrth.BBW.glBBW_output_antitone
#print axioms KPOrth.BBW.orthBBW_of_dominant
#print axioms KPOrth.BBW.orthBBW_quadric_neg_first
#print axioms KPOrth.BBW.purity_margin_small
#print axioms KPOrth.BBW.purity_margin_enlarged_matched
#print axioms KPOrth.BBW.purity_margin_top_tail
#print axioms KPOrth.BBW.lemma31_glBBW_vanish_or_dominant
#print axioms KPOrth.BBW.lemma34_orthBBW_uniqueness
#print axioms KPOrth.BBW.thm41_lhs_collision_or_dominant
#print axioms KPOrth.BBW.thm41_bottom_endpoint_arith
#print axioms KPOrth.BBW.thm41_intermediate_bound
#print axioms KPOrth.BBW.thm41_sharp_q_bound_collisions
#print axioms KPOrth.BBW.thm41_boundary_piece_bbw
#print axioms KPOrth.BBW.OGr27_purity_margins
#print axioms KPOrth.BBW.OGr28_purity_margins

-- Purity (Theorem 1.1): Section 3 & Theorem 1.1 (Purity and Strongness of All KP Blocks)
#print axioms KPOrth.Spin.inKPTopTail_disjoint
#print axioms KPOrth.Purity.mkDualTwistLevi_mem_block
#print axioms KPOrth.Purity.lemma34Summand_diag_exists
#print axioms KPOrth.Purity.lemma34_summand_forces_eq_and_deg0
#print axioms KPOrth.Purity.topTailSummand_diag_exists
#print axioms KPOrth.Purity.top_tail_summand_forces_eq_and_deg0
#print axioms KPOrth.Purity.inKPTopTail_k1_unique
#print axioms KPOrth.Purity.lemma31_pure_and_in_block
#print axioms KPOrth.Purity.theorem32_dual_realization
#print axioms KPOrth.Purity.theorem11_purity_and_strongness

-- Purity (Section 4): Section 4 (Orthogonal Clifford-Staircase Filtration & Matched-Parity Absorption)
#print axioms KPOrth.Section4.prop43_wt_ge_two
#print axioms KPOrth.Section4.prop42_direct_half_even
#print axioms KPOrth.Section4.prop42_direct_int_odd
#print axioms KPOrth.Section4.prop42_small_inner_int_even
#print axioms KPOrth.Section4.prop42_small_inner_half_odd
#print axioms KPOrth.Section4.prop43_twisted_small_inner_mem_big
#print axioms KPOrth.Section4.prop43_big_dichotomy
#print axioms KPOrth.Section4.prop42_base_case
#print axioms KPOrth.Section4.prop43_matched_parity
#print axioms KPOrth.Section4.prop43_matched_parity_even
#print axioms KPOrth.Section4.prop43_matched_parity_odd

-- Fullness (Section 5.1-5.2): Section 5.1-5.2 (Prop 5.1 Obstruction, Prop 5.2 Koszul, Lemmas 5.3 & 5.4)
#print axioms KPOrth.Fullness.so_no_invariant_alt2form
#print axioms KPOrth.Fullness.nilRadMat_isSkew
#print axioms KPOrth.Fullness.prop51_hom_zero
#print axioms KPOrth.Fullness.rank2_koszul_exact
#print axioms KPOrth.Fullness.prop52_koszul_extract
#print axioms KPOrth.Fullness.prop52_ses_iterated_mem
#print axioms KPOrth.Fullness.prop52_ses_extract_r0
#print axioms KPOrth.Fullness.unm_inner_identities
#print axioms KPOrth.Fullness.lemma53_glBBW_vanish_or_dominant
#print axioms KPOrth.Fullness.lemma54_j0_mem_big
#print axioms KPOrth.Fullness.lemma54_right_res_collision
#print axioms KPOrth.Fullness.lemma54_right_res_bound
#print axioms KPOrth.Fullness.lemma54_right_res_top_term

-- Fullness (Section 5.3-5.4): Section 5.3-5.4 (Prop 5.5 Clifford Reduction, Thm 5.6 Lyapunov Elimination, Cor 5.7)
#print axioms KPOrth.Fullness.prop55_lhs_glBBW
#print axioms KPOrth.Fullness.lyapunov_decrease_case1
#print axioms KPOrth.Fullness.lyapunov_decrease_subcase2a
#print axioms KPOrth.Fullness.lyapunov_decrease_subcase2b
#print axioms KPOrth.Fullness.lyapunov_decrease_subcase2c
#print axioms KPOrth.Fullness.koszulBBW_and_lyapunov
#print axioms KPOrth.Fullness.unm_twist_subset_big
#print axioms KPOrth.Fullness.theorem56_lyapunov_elimination
#print axioms KPOrth.Fullness.corollary57_unmatched_absorption
#print axioms KPOrth.Fullness.corollary57_unmatched_odd
#print axioms KPOrth.Fullness.corollary57_unmatched_even

-- Fullness (Section 6 & Theorem 1.2): Section 6 & Theorem 1.2 (Interlocking Induction & Fullness on OGr(k, V))
#print axioms KPOrth.Fullness.zeroLeviWeight_mem_B0
#print axioms KPOrth.Fullness.inKPTopTail_twist_mem_topBig
#print axioms KPOrth.Fullness.topTail_twist_le_topBig
#print axioms KPOrth.Fullness.kpBlockSeq_span_eq_total
#print axioms KPOrth.Fullness.section6_interlocking_induction
#print axioms KPOrth.Fullness.kpTotalSpan_twist_gen_le
#print axioms KPOrth.Fullness.theorem12_fullness

-- Fullness (Corollary 1.3): Corollary 1.3 (Spin(V)-Fibrations & Partial Orthogonal Flag Varieties)
#print axioms KPOrth.Fullness.isZero_of_hom_subsingleton_all
#print axioms KPOrth.Fullness.isZero_of_rightOrthogonal_generators
#print axioms KPOrth.Fullness.isFullSOD_of_fullExceptional
#print axioms KPOrth.Fullness.corollary13_spin_fibration_sod
#print axioms KPOrth.Fullness.full_exceptional_of_relative_fibration
#print axioms KPOrth.Fullness.corollary13_partial_flag_full_exceptional
