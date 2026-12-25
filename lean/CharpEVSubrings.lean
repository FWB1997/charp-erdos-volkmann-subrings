module

public import CharpEVSubrings.ObstructionAtlas
public import CharpEVSubrings.FrobeniusCoinConductor
public import CharpEVSubrings.EntropicStabilizerCore
public import CharpEVSubrings.EntropicRingClassification
public import CharpEVSubrings.Section2AuxLemmas

/-!
# CharpEVSubrings: Root Umbrella Module & `#print axioms` Audit

Imports all five Tier 1 Lean 4.36.0 modules of `charp-erdos-volkmann-subrings` and runs
`#print axioms` on every flagship exported theorem to verify exclusive reliance on the
three standard Lean foundational axioms `{propext, Classical.choice, Quot.sound}`.
-/

-- Module 1: Auxiliary Finite-Scale & Algebraic Lemmas Supporting Section 2 (`Section2AuxLemmas.lean`)
#print axioms CharpEVSubrings.charP_add_pow_prime_pow
#print axioms CharpEVSubrings.purely_inseparable_pow_mem
#print axioms CharpEVSubrings.minimal_k_subring_surj_reduction
#print axioms CharpEVSubrings.minimal_k_subring_surj_reduction_field
#print axioms CharpEVSubrings.truncPoly_isUnit_of_coeff_zero_ne_zero
#print axioms CharpEVSubrings.hensel_lth_root_newton_step
#print axioms CharpEVSubrings.hensel_lth_root_exists_truncPoly
#print axioms CharpEVSubrings.card_dot_eq_zero
#print axioms CharpEVSubrings.discrete_marstrand_energy_identity

-- Module 2: Proposition 1.2 Finite-Scale Obstruction Atlas (`ObstructionAtlas.lean`)
#print axioms CharpEVSubrings.idealFlagSubring_isSubring
#print axioms CharpEVSubrings.idealFlagAddSubgroup_closed_sub_mul
#print axioms CharpEVSubrings.twoStepFlagSubring_card
#print axioms CharpEVSubrings.twoStepFlagSubring_allScale_half_frostman
#print axioms CharpEVSubrings.nonIdealFlag_not_closed_mul
#print axioms CharpEVSubrings.squareZeroSubring_isSubring
#print axioms CharpEVSubrings.nilpotent_subring_non_doubling_card
#print axioms CharpEVSubrings.stabilizer_collapse_m3_prime
#print axioms CharpEVSubrings.stabilizer_collapse_m3_ext
#print axioms CharpEVSubrings.stabilizer_collapse_even
#print axioms CharpEVSubrings.stabilizer_collapse_odd
#print axioms CharpEVSubrings.approx_stabilizer_le_one_on_subring
#print axioms CharpEVSubrings.nonmonomial_f2_subring_card_and_even_val
#print axioms CharpEVSubrings.shifted_subring_add_zero_doubling_and_mul_disjoint

-- Module 3: Proposition 1.3 Frobenius Lift & Brauer Conductors (`FrobeniusCoinConductor.lean`)
#print axioms CharpEVSubrings.frobenius_residue_lift_pow
#print axioms CharpEVSubrings.frobenius_residue_lift_mem_subring
#print axioms CharpEVSubrings.frobenius_residue_lift_mem_subring_finiteField
#print axioms CharpEVSubrings.brauer_frobenius_semigroup_cover
#print axioms CharpEVSubrings.brauer_bound_le_L_mul_pred
#print axioms CharpEVSubrings.sharpness_two_gen_conductor_bound
#print axioms CharpEVSubrings.subring_ideal_conductor_of_residue_surj
#print axioms CharpEVSubrings.nonunital_subring_generalized_conductor_no_residue_surj
#print axioms CharpEVSubrings.subring_generalized_conductor_no_residue_surj
#print axioms CharpEVSubrings.exact_subring_top_scale_dichotomy

-- Module 4: Theorem 1.4(a) BSG-Free Zero-Divisor Entropic Stabilizer Core (`EntropicStabilizerCore.lean`)
#print axioms CharpEVSubrings.hom_add_entropy_diff_le
#print axioms CharpEVSubrings.hom_rdist_le
#print axioms CharpEVSubrings.proj_subgroup_log_card_ge
#print axioms CharpEVSubrings.projTrunc_submodule_finrank_ge
#print axioms CharpEVSubrings.entropic_approx_stabilizer_hom_bound
#print axioms CharpEVSubrings.entropic_approx_stabilizer_bound
#print axioms CharpEVSubrings.entropic_approx_stabilizer_finrank_bound
#print axioms CharpEVSubrings.markov_half_mass_good_multipliers
#print axioms CharpEVSubrings.frostman_entropy_lower_bound
#print axioms CharpEVSubrings.frostman_half_mass_proj_card_lower
#print axioms CharpEVSubrings.truncPoly_entropic_pfr_all_primes
#print axioms CharpEVSubrings.truncPoly_entropic_pfr_char2

-- Module 5: Theorem 1.4(b) & Corollary 1.5 Entropic Ring Classification & Expansion (`EntropicRingClassification.lean`)
#print axioms CharpEVSubrings.direct_affine_pureProd_dim_bound_of_sub
#print axioms CharpEVSubrings.entropic_ring_step23_core
#print axioms CharpEVSubrings.theorem1_4b_entropic_approx_subring_classification
#print axioms CharpEVSubrings.theorem1_4b_entropic_approx_subring_classification_char2
#print axioms CharpEVSubrings.corollary1_5a_generator_escaped_ring_expansion
#print axioms CharpEVSubrings.corollary1_5a_generator_escaped_ring_expansion_char2
#print axioms CharpEVSubrings.cantor_uniform_twisted_tree_mass_lt_half
#print axioms CharpEVSubrings.corollary1_5b_uniform_cantor_entropic_expansion
#print axioms CharpEVSubrings.corollary1_5b_uniform_cantor_entropic_expansion_char2
