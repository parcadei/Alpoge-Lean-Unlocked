module

public import P.FixedPairDecomposition_M43373

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem bilinear_form_average (h : ∀ i, c ≤ matrix_family_bilinear_form (u i) z) (N : ℕ) : c ≤ matrix_family_bilinear_form (disjoint_average_norm_dist_bounds u N) z := by
  refine le_trans ?_ ((average_pairing_and_variance u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [Had_100 X] in
theorem bilinear_lower_bound_of_tendsto (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ matrix_family_bilinear_form (u i) z) : c ≤ matrix_family_bilinear_form x z :=
  ge_of_tendsto' ((continuous_bilinear_form_1.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def prime_model_pair (O : PrimeLinearModel D η l G) (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : O.T.N.F :=
  RationalSymplecticTransport η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (exists_bounded_degree_map η l) (reduce_finsupp_mod_prime a)
def scale_transition_filtration (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) : W.M.F :=
  coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) (exists_bounded_degree_map η l) (prime_power_residue_family p j 0) ⊞₂ coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η l) 0 (prime_power_residue_family p j 1)

theorem bilinear_form_le_transfer_1 (O : PrimeLinearModel D η l G) (u u' : W.M.F) : matrix_family_bilinear_form u u' ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate u) (O.transfer_invariant_valuation_predicate u') :=
  (Mri_100.pairing_le_and_norm_eq _ _ _ u u').1
theorem transfer_preserves_size (O : PrimeLinearModel D η l G) (u : W.M.F) : isi_100 (O.transfer_invariant_valuation_predicate u) = isi_100 u := (Mri_100.pairing_le_and_norm_eq _ _ _ u u).2

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem equivariant_filtration_up_succ : EquivariantFiltrationAssignment (G.up (j + 1)) := (hG.lifted_filtration_properties h j.le_succ).1
theorem valuation_predicate_add_lifts {a b : ℕ} (hab : a ≠ b) :
    O.G' (lie_preservation_equations a) ⊞₂ O.G' (lie_preservation_equations b) = O.transfer_invariant_valuation_predicate (G.up (j + 1) (prime_power_residue_family p j a) ⊞₂ G.up (j + 1) (prime_power_residue_family p j b)) :=
  (transfer_pair_reduction O h hG 1 hab).trans (by rw [fiber_reduction_term, sum_pair_eq_binary_sum hab]; rfl)
theorem pair_add_of_nonzero_reductions {a b : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) (hb : reduce_finsupp_mod_prime b ≠ 0) : O.Z.independence_condition (O.G' a ⊞₂ O.G' b) :=
  O.Z.admissible_locus_structure.cone.box _ (O.image_condition_of_nonzero_reduction h hG ha) _ (O.image_condition_of_nonzero_reduction h hG hb)
theorem local_test_integral_sq {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) : isi_100 (G.up (j + 1) L) ^ 2 = j * det_scaled_evaluations_eq_smul η :=
  hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))
theorem raised_pairing_eq_zero {L L' : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 (exi_114 L L')) :
    matrix_family_bilinear_form (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := uniform_pair_iff.1 hL
  bilinear_form_eq_zero_of_indep i ((equivariant_filtration_up_succ h hG).preserved_under_nonneg_shift L u) ((equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u) ((equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u')
theorem linear_coeff_square_eq : isi_100 (O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1)) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
  rw [valuation_predicate_add_lifts O h hG zero_ne_one, transfer_preserves_size, norm_add_sq_1, local_test_integral_sq h hG (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable, local_test_integral_sq h hG (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable,
    raised_pairing_eq_zero h hG (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable]
  ring
theorem pair_norm_sq_eq_add_integral : isi_100 (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 =
    RationalSymplecticTransport η l ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p := by
  rw [prime_model_pair, norm_add_sq_1, gauss_valuation_smul, mul_pow, linear_coeff_square_eq O h hG, ← pairing_self_eq_norm_sq (O.Z.F _ _),
    O.Z.bilinear_form_eq_integral_mul (measurable_bounded_interval_profile η l) (measurable_bounded_interval_profile η l) (reduce_lie_equations_ne_zero 0), O.exists_computable_theta_level h hG, bilinear_form_smul_left,
    ((pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1)).frame_vanishing_and_independence (measurable_bounded_interval_profile η l)).1 _ (reduce_lie_equations_ne_zero 0)]
  ring
omit hG in
theorem integral_product_bound_1 : isi_100 (scale_transition_filtration D η l j) ^ 2 =
    RationalSymplecticTransport η l ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p := by
  have zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
  rw [← pairing_self_eq_norm_sq, scale_transition_filtration, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, (residue_profile_add_1 D (measurable_bounded_transform (measurable_bounded_interval_profile η l)) (measurable_bounded_transform zero)
    (measurable_bounded_transform (measurable_bounded_interval_profile η l)) (measurable_bounded_transform zero) (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable).2, ← coefficient_bound_of_algebraic_independence, ← coefficient_bound_of_algebraic_independence,
    pairing_same_level h (measurable_bounded_interval_profile η l) (measurable_bounded_interval_profile η l) (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable, pairing_same_level h zero zero (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable]
  simp
  ring

theorem fiber_embedding_bound (g : fib_100 p j) (a : ℕ) : fiber_weight_condition_1 G g (Finsupp.single a (-1)) ((fiber_nilpotent_generators_1 even_embedding g a).exi_106 W) := by
  have := fiber_weight_even_embedding h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [even_embedding_counterexample_bound, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem two_point_bound_eq_one_bound (i : ℕ) : GermExpressionBound (fiber_index_right p j i) {0, 1} = GermExpressionBound 1 {0, 1} :=
  germ_pair_congr ((paired_coordinate_update i).2.2 0 (by omega) (by omega)) ((paired_coordinate_update i).2.2 1 (by omega) (by omega))
theorem prime_scale_pair_relation (i : ℕ) : fiber_weight_condition_1 G (fiber_index_right p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (prime_scale_element W j (2 * i + 2) (2 * i + 3)) := by
  rw [← paired_index_condition_eq, even_embedding_uniform_bound _ zero_ne_one]
  exact (fiber_embedding_bound h hG _ 0).box h hG (fiber_embedding_bound h hG _ 1)

variable {O} {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem two_point_condition_rescale (hu : fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (prime_power_modulus_comparison p l)) u) (i : ℕ) :
    fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η l)) (local_filtration_transform j (exists_aeval_compatible_specialization η l) u i) := by
  refine transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i) ?_
  have e : finite_prime_weights {0, 1} (RationalSymplecticTransport η l) = finite_prime_weights {0, 1} (prime_power_modulus_comparison p l) +
      (exists_aeval_compatible_specialization η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [pair_weight_eq_add_single zero_ne_one, pair_weight_eq_add_single zero_ne_one, unique_index_of_valuation_lt_one h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu).box h hG ((prime_scale_pair_relation h hG i).smul h hG (exists_aeval_compatible_specialization η l))

theorem eventually_plane_integral_estimate (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) u) (i : ℕ) :
    isi_100 (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (local_filtration_transform j (exists_aeval_compatible_specialization η l) u i)) (prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η l
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 g₀.eventually_norm_sub_fderiv_le_second_variable
  have local_derivation_defect_le := pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1)
  set V := O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1) with hV
  set ψ := O.Z.F (exists_bounded_degree_map η l) (reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) with h_loc_20390
  set n := prime_scale_element W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * det_scaled_evaluations_eq_smul η)) ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate n) V := by
    rw [hV, valuation_predicate_add_lifts O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (bilinear_form_le_transfer_1 O _ _)
    have f₀ := (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₀
    have f₁ := (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₁
    have par : _ + _ = _ := elimination_of_disjoint (W := W) (evaluation_of_bounded_parameters (prime_model_unit_interval_spec i) (joint_parameter_comparison (equivariant_filtration_up_succ h hG).eqv (equivariant_filtration_up_succ h hG).eqv g₀.eventually_norm_sub_fderiv_le_second_variable))
    rw [paired_index_condition_eq, (prime_model_unit_interval_spec i).top, matrix_family_pairing_comm, bilinear_form_add g₀.eventually_norm_sub_fderiv_le_second_variable (f₀.mono (observable_relation_prime_power_zero_one _ _)) (f₁.mono (coordinate_pair_relation _ _)),
      (independent_sum_and_orthogonality ind).1, bilinear_add_eq_right_of_indep ind (mem_polar_cone_of_local u₀.1) (bounded_parameter_set_of_loc u₀.1) (bounded_parameter_set_of_loc u₁.1) f₁, binary_sum_comm,
      bilinear_add_eq_right_of_indep ind.symm (mem_polar_cone_of_local u₁.1) (bounded_parameter_set_of_loc u₁.1) (bounded_parameter_set_of_loc u₀.1) f₀, (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matrix_family_pairing_comm]
    linarith
  have n₂ : -∫ μ, (exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate n) ψ := by
    have m₀ := (O.paired_integrals_eq_diagonal h hG hψ (fiber_index_right p j i) 0 0).2
    have m₁ := (O.paired_integrals_eq_diagonal h hG hψ (fiber_index_right p j i) 1 0).2
    rw [(paired_coordinate_update i).2.2 0 (by omega) (by omega), O.exists_computable_theta_level h hG] at m₀ m₁
    rw [hn, ← paired_index_condition_eq, even_embedding_uniform_bound _ zero_ne_one, PrimeLinearModel.transfer_invariant_valuation_predicate,
      (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (fiber_embedding_bound h hG _ 0)) (mem_fiber_of_witness (fiber_embedding_bound h hG _ 1))).2.1, matrix_family_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_box_add_of_opposite _ _ _)
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm ψ, m₀, m₁]
    simp
  have c₁ : prime_power_modulus_comparison p l * (2 * (j * det_scaled_evaluations_eq_smul η)) ≤ matrix_family_bilinear_form V (O.transfer_invariant_valuation_predicate u) := by
    rw [hu.transfer_invariant_valuation_predicate]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_box_add_of_opposite _ _ _)).trans (pairing_box_add_of_opposite _ _ _))
    rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, linear_coeff_square_eq O h hG, (local_derivation_defect_le.frame_vanishing_and_independence (hb.hp.ind_100 hS)).1 _ (by simp),
      (local_derivation_defect_le.frame_vanishing_and_independence (hb.hm.ind_100 hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (exists_bounded_degree_map η l μ * exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p + exists_aeval_compatible_specialization η l * ∫ μ, (exists_bounded_degree_map η l μ : ℝ) ∂rea_101 p ≤ matrix_family_bilinear_form ψ (O.transfer_invariant_valuation_predicate u) := by
    rw [hu.transfer_invariant_valuation_predicate]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_box_add_of_opposite _ _ _)).trans (pairing_box_add_of_opposite _ _ _))
    have hd : (Finsupp.single 0 1 : finite_coordinate_space p) ≠ 0 := by simp
    have hθ : measurable_bounded_on_fundamental_interval p fun _ => exists_aeval_compatible_specialization η l := measurable_bounded_on_fundamental_interval.const _
    have add := pairing_box_add_of_opposite (O.Z.F (exists_bounded_degree_map η l) (Finsupp.single 0 1)) (O.Z.F (exists_bounded_degree_map η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => exists_aeval_compatible_specialization η l) (Finsupp.single 0 1))
    rw [← O.Z.configuration_add_eq_union hψ hθ hd, O.Z.bilinear_form_eq_integral_mul hψ hψ hd, O.Z.bilinear_form_eq_integral_mul hψ hθ hd, O.Z.bilinear_form_eq_integral_mul hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, h_loc_20390, (local_derivation_defect_le.frame_vanishing_and_independence hψ).1 _ (reduce_lie_equations_ne_zero 0), reduce_lie_equation,
      O.Z.bilinear_form_eq_integral_mul hψ (hb.hp.ind_100 hS) hd, O.Z.bilinear_eq_zero_of_linear_independent hψ (hb.hm.ind_100 hS) (linear_independent_single_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.exists_computable_theta_level h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_ico_eq_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.fundamental_interval_upper_bound h hA hμ]
  rw [local_filtration_transform, PrimeLinearModel.transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu.lift_single_coordinate_1))
    (mem_fiber_of_witness ((prime_scale_pair_relation h hG i).smul h hG (exists_aeval_compatible_specialization η l)))).2.1, O.T.map_nnreal_smul_1, pair_norm_sq_eq_add_integral O h hG, matrix_family_pairing_comm]
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  have b₁ := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate u) (RationalSymplecticTransport η l • V) ψ
  have b₂ := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate n) (RationalSymplecticTransport η l • V) ψ
  rw [matrix_family_bilinear_form_smul_right] at b₁ b₂
  rw [matrix_family_bilinear_form_smul_right, prime_model_pair, ← hV, ← h_loc_20390, matrix_family_pairing_comm _ (O.transfer_invariant_valuation_predicate u), matrix_family_pairing_comm _ (O.transfer_invariant_valuation_predicate n)]
  rw [matrix_family_pairing_comm] at c₁ c₂
  rw [unique_index_of_valuation_lt_one h, NNReal.coe_add] at c₁
  have r := (RationalSymplecticTransport η l).coe_nonneg
  have t := (exists_aeval_compatible_specialization η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure TwoPointTestFunction (O : PrimeLinearModel D η l G) (u Φ : W.M.F) : Prop where
  eventually_one_le_weighted_norm_sq : Φ ∈ reduction_fiber_set G 1 {0, 1} (RationalSymplecticTransport η l)
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Φ = prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)
  on : supported_on_variables (prime_index_block p j 0 1) Φ
  mab_100 : SquareCornerBounds (prime_coordinate W j) Φ (scale_transition_filtration D η l j)
  cut : bou_100 (relation_term_family p j 0 1) Φ → mat_100 W (exists_aeval_compatible_specialization η l) u = Φ

theorem exists_ultralimit_functional (hb : FundamentalIntervalBounds p η l h_arg_3299 h_arg_7021) (hS : MeasurableSet S) (hA : exists_group_factorization η l ⊆ S)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l) (S.indicator h_arg_3299) (S.indicator h_arg_7021) u) : ∃ Φ, TwoPointTestFunction O u Φ := by
  have hp : 3 ≤ p := by linarith [h.meromorphic_data]
  have frame_vanishing_and_independence := fun {a} (ha : measurable_bounded_on_fundamental_interval p a) => measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l) ha
  obtain ⟨C, up⟩ := compare_local_measure_profiles D hp (frame_vanishing_and_independence (hb.hp.ind_100 hS)) (frame_vanishing_and_independence (hb.hm.ind_100 hS)) (exists_aeval_compatible_specialization η l) hu.fix hu.mab_100
    (ξ := scale_transition_filtration D η l j) (by
      rw [scale_transition_filtration, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence]
      congr 1
      · exact residue_profile_congr D (measurable_bounded_transform (measurable_bounded_interval_profile η l))
          (fun i => (frame_vanishing_and_independence (hb.hp.ind_100 hS) i).fg_adjoin_and_is_transcendence_basis measurable_const)
          (fun i hi μ hμ => (hb.localized_indicator_weight_sub_eq h hA hi hμ).1.symm) (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable
      · exact residue_profile_congr D (measurable_bounded_transform (measurable_bounded_on_fundamental_interval.const 0))
          (fun i => (frame_vanishing_and_independence (hb.hm.ind_100 hS) i).fg_adjoin_and_is_transcendence_basis measurable_const)
          (fun i hi μ hμ => (hb.localized_indicator_weight_sub_eq h hA hi hμ).2.symm) (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable)
  set coordinate_values := prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1)
  set β : ℕ → ℕ → W.M.F := fun m N => disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j (exists_aeval_compatible_specialization η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have lift_single_coordinate_1 : ∀ m N, fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η l)) (β m N) := fun m N =>
    fiber_weight_condition_1.invariant_family_of_coefficient_bounds h hG (fun i => two_point_condition_rescale h hG hu.lift_single_coordinate_1 (m + i)) N
  have low : ∀ m N, isi_100 coordinate_values ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (β m N)) coordinate_values := fun m N => by
    rw [hβ, PrimeLinearModel.transfer_invariant_valuation_predicate, adjoint_local_model_bound h hG O.T fun i => mem_fiber_of_witness (two_point_condition_rescale h hG hu.lift_single_coordinate_1 (m + i))]
    exact bilinear_form_average (fun i => eventually_plane_integral_estimate h hG hb hS hA hu (m + i)) N
  have pairing_bound_of_geometric_decay : ∀ m N, dist (O.transfer_invariant_valuation_predicate (β m N)) coordinate_values ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [integral_product_bound_1 h, ← pair_norm_sq_eq_add_integral O h hG] at this
    rw [dist_sq_eq_symm_integral, transfer_preserves_size]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_loc_3 : ∀ m, Tendsto (fun N => O.transfer_invariant_valuation_predicate (β m N)) atTop (𝓝 coordinate_values) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [pairing_bound_of_geometric_decay m N])) ε)
  have iso : ∀ {x y}, x ∈ local_model_submodule_2 G 1 → y ∈ local_model_submodule_2 G 1 → dist (O.transfer_invariant_valuation_predicate x) (O.transfer_invariant_valuation_predicate y) = dist x y := fun hx hy =>
    (fiber_map_dist_and_add h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_loc_3 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_fiber_of_witness (lift_single_coordinate_1 0 _)) (mem_fiber_of_witness (lift_single_coordinate_1 0 _))] using this
  have eventually_one_le_weighted_norm_sq : Φ ∈ reduction_fiber_set G 1 {0, 1} (RationalSymplecticTransport η l) := mem_closure_of_tendsto lim (Eventually.of_forall (lift_single_coordinate_1 0))
  have transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Φ = coordinate_values := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_loc_3 0)
    simpa only [iso (mem_fiber_of_witness (lift_single_coordinate_1 0 _)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← transfer_invariant_valuation_predicate, iso (mem_fiber_of_witness (lift_single_coordinate_1 m _)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)] using tendsto_iff_dist_tendsto_zero.1 (h_loc_3 m))
  have on : supported_on_variables (prime_index_block p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_translate_dist_sq (p := p) (j := j) I
    refine (fixed_points_box_cone_is_closed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (average_pairing_and_variance _ N).2.2.2 _ ((fixed_points_box_cone_is_closed {γ}).1.clo_100 (fixed_points_box_cone_is_closed {γ}).2) fun i _ _ e => ?_
    exact e ▸ local_transform_support hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, eventually_one_le_weighted_norm_sq, transfer_invariant_valuation_predicate, on, le_antisymm ?_ (matrix_weight_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [pairing_bound_of_geometric_decay 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, mat_100 W (exists_aeval_compatible_specialization η l) u = filtration_level_condition_bounded_filtration_map (relation_term_family p j 0 1) (local_filtration_transform j (exists_aeval_compatible_specialization η l) u i) := fun i => by
      rw [signed_indicator_eq_and_abs (prime_model_unit_interval_spec i) hu.fix, paired_index_condition_eq, local_filtration_transform]
    have cone := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (relation_term_family p j 0 1)
    have h₁ : isi_100 (mat_100 W (exists_aeval_compatible_specialization η l) u) ^ 2 ≤ matrix_family_bilinear_form Φ (mat_100 W (exists_aeval_compatible_specialization η l) u) :=
      bilinear_lower_bound_of_tendsto lim fun N => bilinear_form_average (fun i => by rw [pr (0 + i)]; exact (closed_cone_projection_spec cone.1 cone.2 _).2.1.ge) N
    have h₂ := (closed_cone_projection_spec cone.1 cone.2 (local_filtration_transform j (exists_aeval_compatible_specialization η l) u 0)).2.2.2.2 Φ fix
    have h₃ := eventually_plane_integral_estimate h hG hb hS hA hu 0
    rw [← filtration_level_condition_bounded_filtration_map, ← pr 0] at h₂
    rw [show prime_model_pair O (lie_preservation_equations 0) (lie_preservation_equations 1) = O.transfer_invariant_valuation_predicate Φ from transfer_invariant_valuation_predicate.symm, transfer_preserves_size,
      (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (two_point_condition_rescale h hG hu.lift_single_coordinate_1 0)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)).2.2] at h₃
    have h₄ := dist_sq_eq_symm_integral Φ (mat_100 W (exists_aeval_compatible_specialization η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
