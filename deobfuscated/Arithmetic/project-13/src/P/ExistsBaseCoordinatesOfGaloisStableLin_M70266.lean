import P.HasDerivAtChartAffineLine_M59694

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues.CutOutInWeight_1
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis PrimeLocalAnalysis.PrimeIndexedMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l η' l' : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}

class MeasurableRealSet where
  S : Set ℝ
  mea_102 : MeasurableSet S
variable [K : MeasurableRealSet]
def exists_bounded_degree_map (η l : ℝ) : ℝ → ℝ≥0 := K.S.indicator (PrimeLocalAnalysis.exists_bounded_degree_map η l)
theorem measurable_bounded_interval_profile (η l : ℝ) : measurable_bounded_on_fundamental_interval p (exists_bounded_degree_map η l) := (PrimeLocalAnalysis.measurable_bounded_interval_profile η l).ind_100 K.mea_102
section h_arg_5907
variable {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0}
theorem indicator_integral_difference (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l')
    (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    localized_weight_1 η l j (prime_power_modulus_comparison p l') (K.S.indicator h_arg_3299) i μ - exists_aeval_compatible_specialization η' l' =
        localized_weight_1 η l j (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') i μ ∧
      localized_weight_1 η l j (prime_power_modulus_comparison p l') (K.S.indicator h_arg_7021) i μ - exists_aeval_compatible_specialization η' l' =
          localized_weight_1 η l j (RationalSymplecticTransport η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : K.S.indicator h_arg_3299 μ - exists_aeval_compatible_specialization η' l' = exists_bounded_degree_map η' l' μ := by
    by_cases hS : μ ∈ K.S <;> simp [exists_bounded_degree_map, hS, v₂]
  have minus : K.S.indicator h_arg_7021 μ - exists_aeval_compatible_specialization η' l' = 0 := by
    by_cases hS : μ ∈ K.S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [unique_index_of_valuation_lt_one h']
  by_cases hw : μ ∈ exists_group_factorization η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [localized_weight_1, window_indicator, ite_apply, hw, lt, lt.ne]
    · simp [localized_weight_1, window_indicator, ite_apply, hw, plus, minus]
    · simp [localized_weight_1, window_indicator, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [localized_weight_1, window_indicator, ite_apply, hw, i₀, plus, minus]
theorem fundamental_interval_upper_bound (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021) (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (K.S.indicator h_arg_3299 μ * exists_bounded_degree_map η' l' μ : ℝ) =
        exists_bounded_degree_map η' l' μ * exists_bounded_degree_map η' l' μ + exists_aeval_compatible_specialization η' l' * exists_bounded_degree_map η' l' μ := by
  by_cases hS : μ ∈ K.S
  · simpa [exists_bounded_degree_map, hS] using hb.fundamental_interval_upper_bound h' (Set.subset_univ _) hμ
  · simp [exists_bounded_degree_map, hS]
end h_arg_5907

def prime_model_pair (O : PrimeLinearModel D η l G) (η' l' : ℝ) (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : O.T.N.F :=
  RationalSymplecticTransport η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (exists_bounded_degree_map η' l') (reduce_finsupp_mod_prime a)
def scale_transition_filtration (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η' l') (exists_bounded_degree_map η' l') (prime_power_residue_family p j 0) ⊞₂ coefficient_bound_of_algebraic_independence D η l j (RationalSymplecticTransport η' l') 0 (prime_power_residue_family p j 1)

variable [W.IsDense] (O : PrimeLinearModel D η l G) (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG
theorem pair_norm_sq_eq_add_integral : isi_100 (prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 =
    RationalSymplecticTransport η' l' ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η' l' μ * exists_bounded_degree_map η' l' μ : ℝ) ∂rea_101 p := by
  rw [prime_model_pair, norm_add_sq_1, gauss_valuation_smul, mul_pow, linear_coeff_square_eq O h hG, ← pairing_self_eq_norm_sq (O.Z.F _ _),
    O.Z.bilinear_form_eq_integral_mul (measurable_bounded_interval_profile η' l') (measurable_bounded_interval_profile η' l') (reduce_lie_equations_ne_zero 0), O.exists_computable_theta_level h hG, bilinear_form_smul_left,
    ((pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1)).frame_vanishing_and_independence (measurable_bounded_interval_profile η' l')).1 _ (reduce_lie_equations_ne_zero 0)]
  ring
omit hG in
theorem integral_product_bound_1 : isi_100 (scale_transition_filtration D η l j η' l') ^ 2 =
    RationalSymplecticTransport η' l' ^ 2 * (2 * (j * det_scaled_evaluations_eq_smul η)) + ∫ μ, (exists_bounded_degree_map η' l' μ * exists_bounded_degree_map η' l' μ : ℝ) ∂rea_101 p := by
  have zero : measurable_bounded_on_fundamental_interval p 0 := measurable_bounded_on_fundamental_interval.const 0
  rw [← pairing_self_eq_norm_sq, scale_transition_filtration, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, (residue_profile_add_1 D (measurable_bounded_transform (measurable_bounded_interval_profile η' l')) (measurable_bounded_transform zero)
    (measurable_bounded_transform (measurable_bounded_interval_profile η' l')) (measurable_bounded_transform zero) (general_position_of_ne_1 zero_ne_one).eventually_norm_sub_fderiv_le_second_variable).2,
        ← coefficient_bound_of_algebraic_independence, ← coefficient_bound_of_algebraic_independence,
    pairing_same_level h (measurable_bounded_interval_profile η' l') (measurable_bounded_interval_profile η' l') (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable,
        pairing_same_level h zero zero (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable]
  simp
  ring

variable {O} (h' : PrimeLocalAnalysis.HomogeneousEliminationData p η' l') {h_arg_3299 h_arg_7021 : ℝ → ℝ≥0} {u : W.M.F}
include h'
theorem two_point_condition_rescale (hu : fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (prime_power_modulus_comparison p l')) u) (i : ℕ) :
    fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η' l')) (local_filtration_transform j (exists_aeval_compatible_specialization η' l') u i) := by
  refine transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i) ?_
  have e : finite_prime_weights {0, 1} (RationalSymplecticTransport η' l') = finite_prime_weights {0, 1} (prime_power_modulus_comparison p l') +
      (exists_aeval_compatible_specialization η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [pair_weight_eq_add_single zero_ne_one, pair_weight_eq_add_single zero_ne_one, unique_index_of_valuation_lt_one h', smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu).box h hG ((prime_scale_pair_relation h hG i).smul h hG (exists_aeval_compatible_specialization η' l'))

theorem eventually_plane_integral_estimate (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l') (K.S.indicator h_arg_3299) (K.S.indicator h_arg_7021) u) (i : ℕ) :
    isi_100 (prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1)) ^ 2 ≤
            matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (local_filtration_transform j (exists_aeval_compatible_specialization η' l') u i)) (prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η' l'
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 g₀.eventually_norm_sub_fderiv_le_second_variable
  have local_derivation_defect_le := pair_add_of_nonzero_reductions O h hG (reduce_lie_equations_ne_zero 0) (reduce_lie_equations_ne_zero 1)
  set V := O.G' (lie_preservation_equations 0) ⊞₂ O.G' (lie_preservation_equations 1) with hV
  set ψ := O.Z.F (exists_bounded_degree_map η' l') (reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) with h_loc_20390
  set n := prime_scale_element W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * det_scaled_evaluations_eq_smul η)) ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate n) V := by
    rw [hV, valuation_predicate_add_lifts O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (bilinear_form_le_transfer_1 O _ _)
    have f₀ := (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₀
    have f₁ := (equivariant_filtration_up_succ h hG).eqv.exists_base_coordinates_of_galois_stable_line u₁
    have par : _ + _ = _ := elimination_of_disjoint (W := W)
        (evaluation_of_bounded_parameters (prime_model_unit_interval_spec i) (joint_parameter_comparison (equivariant_filtration_up_succ h hG).eqv (equivariant_filtration_up_succ h hG).eqv g₀.eventually_norm_sub_fderiv_le_second_variable))
    rw [paired_index_condition_eq, (prime_model_unit_interval_spec i).top, matrix_family_pairing_comm,
        bilinear_form_add g₀.eventually_norm_sub_fderiv_le_second_variable (f₀.mono (observable_relation_prime_power_zero_one _ _)) (f₁.mono (coordinate_pair_relation _ _)),
      (independent_sum_and_orthogonality ind).1, bilinear_add_eq_right_of_indep ind (mem_polar_cone_of_local u₀.1) (bounded_parameter_set_of_loc u₀.1) (bounded_parameter_set_of_loc u₁.1) f₁, binary_sum_comm,
      bilinear_add_eq_right_of_indep ind.symm (mem_polar_cone_of_local u₁.1) (bounded_parameter_set_of_loc u₁.1) (bounded_parameter_set_of_loc u₀.1) f₀,
          (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.lifted_filtration_properties h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matrix_family_pairing_comm]
    linarith
  have n₂ : -∫ μ, (exists_bounded_degree_map η' l' μ : ℝ) ∂rea_101 p ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate n) ψ := by
    have m₀ := (O.paired_integrals_eq_diagonal h hG hψ (fiber_index_right p j i) 0 0).2
    have m₁ := (O.paired_integrals_eq_diagonal h hG hψ (fiber_index_right p j i) 1 0).2
    rw [(paired_coordinate_update i).2.2 0 (by omega) (by omega), O.exists_computable_theta_level h hG] at m₀ m₁
    rw [hn, ← paired_index_condition_eq, even_embedding_uniform_bound _ zero_ne_one, PrimeLinearModel.transfer_invariant_valuation_predicate,
      (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (fiber_embedding_bound h hG _ 0)) (mem_fiber_of_witness (fiber_embedding_bound h hG _ 1))).2.1,
          matrix_family_pairing_comm]
    refine le_trans (le_of_eq ?_) (pairing_box_add_of_opposite _ _ _)
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm ψ, m₀, m₁]
    simp
  have c₁ : prime_power_modulus_comparison p l' * (2 * (j * det_scaled_evaluations_eq_smul η)) ≤ matrix_family_bilinear_form V (O.transfer_invariant_valuation_predicate u) := by
    rw [hu.transfer_invariant_valuation_predicate]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_box_add_of_opposite _ _ _)).trans (pairing_box_add_of_opposite _ _ _))
    rw [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, linear_coeff_square_eq O h hG, (local_derivation_defect_le.frame_vanishing_and_independence (hb.hp.ind_100 K.mea_102)).1 _ (by simp),
      (local_derivation_defect_le.frame_vanishing_and_independence (hb.hm.ind_100 K.mea_102)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (exists_bounded_degree_map η' l' μ * exists_bounded_degree_map η' l' μ : ℝ) ∂rea_101 p + exists_aeval_compatible_specialization η' l' * ∫ μ,
      (exists_bounded_degree_map η' l' μ : ℝ) ∂rea_101 p ≤
      matrix_family_bilinear_form ψ (O.transfer_invariant_valuation_predicate u) := by
    rw [hu.transfer_invariant_valuation_predicate]
    refine le_trans ?_ ((add_le_add le_rfl (pairing_box_add_of_opposite _ _ _)).trans (pairing_box_add_of_opposite _ _ _))
    have hd : (Finsupp.single 0 1 : finite_coordinate_space p) ≠ 0 := by simp
    have hθ : measurable_bounded_on_fundamental_interval p fun _ => exists_aeval_compatible_specialization η' l' := measurable_bounded_on_fundamental_interval.const _
    have add := pairing_box_add_of_opposite (O.Z.F (exists_bounded_degree_map η' l') (Finsupp.single 0 1))
        (O.Z.F (exists_bounded_degree_map η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => exists_aeval_compatible_specialization η' l') (Finsupp.single 0 1))
    rw [← O.Z.configuration_add_eq_union hψ hθ hd, O.Z.bilinear_form_eq_integral_mul hψ hψ hd, O.Z.bilinear_form_eq_integral_mul hψ hθ hd, O.Z.bilinear_form_eq_integral_mul hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, h_loc_20390, (local_derivation_defect_le.frame_vanishing_and_independence hψ).1 _ (reduce_lie_equations_ne_zero 0), reduce_lie_equation,
      O.Z.bilinear_form_eq_integral_mul hψ (hb.hp.ind_100 K.mea_102) hd,
          O.Z.bilinear_eq_zero_of_linear_independent hψ (hb.hm.ind_100 K.mea_102) (linear_independent_single_pair zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.exists_computable_theta_level h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.measure_compl_ico_eq_zero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [fundamental_interval_upper_bound hb h' hμ]
  rw [local_filtration_transform, PrimeLinearModel.transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (transfer_condition_of_germ_eq h hG (two_point_bound_eq_one_bound i).symm hu.lift_single_coordinate_1))
    (mem_fiber_of_witness ((prime_scale_pair_relation h hG i).smul h hG (exists_aeval_compatible_specialization η' l')))).2.1, O.T.map_nnreal_smul_1, pair_norm_sq_eq_add_integral O h hG,
        matrix_family_pairing_comm]
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  have b₁ := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate u) (RationalSymplecticTransport η' l' • V) ψ
  have b₂ := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate n) (RationalSymplecticTransport η' l' • V) ψ
  rw [matrix_family_bilinear_form_smul_right] at b₁ b₂
  rw [matrix_family_bilinear_form_smul_right, prime_model_pair, ← hV, ← h_loc_20390, matrix_family_pairing_comm _ (O.transfer_invariant_valuation_predicate u), matrix_family_pairing_comm _ (O.transfer_invariant_valuation_predicate n)]
  rw [matrix_family_pairing_comm] at c₁ c₂
  rw [unique_index_of_valuation_lt_one h', NNReal.coe_add] at c₁
  have r := (RationalSymplecticTransport η' l').coe_nonneg
  have t := (exists_aeval_compatible_specialization η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t,
      mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure TwoPointTestFunction (O : PrimeLinearModel D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  eventually_one_le_weighted_norm_sq : Φ ∈ reduction_fiber_set G 1 {0, 1} (RationalSymplecticTransport η' l')
  transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Φ = prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1)
  on : supported_on_variables (prime_index_block p j 0 1) Φ
  mab_100 : SquareCornerBounds (prime_coordinate W j) Φ (scale_transition_filtration D η l j η' l')
  cut : bou_100 (relation_term_family p j 0 1) Φ → mat_100 W (exists_aeval_compatible_specialization η' l') u = Φ

theorem exists_ultralimit_functional (hb : FundamentalIntervalBounds p η' l' h_arg_3299 h_arg_7021)
    (hu : FixedPairDecomposition O (prime_power_modulus_comparison p l') (K.S.indicator h_arg_3299) (K.S.indicator h_arg_7021) u) : ∃ Φ, TwoPointTestFunction O η' l' u Φ := by
  have hp : 3 ≤ p := by linarith [h.meromorphic_data]
  have frame_vanishing_and_independence := fun {a} (ha : measurable_bounded_on_fundamental_interval p a) =>
      measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := prime_power_modulus_comparison p l') ha
  obtain ⟨C, up⟩ := compare_local_measure_profiles D hp (frame_vanishing_and_independence (hb.hp.ind_100 K.mea_102)) (frame_vanishing_and_independence (hb.hm.ind_100 K.mea_102))
      (exists_aeval_compatible_specialization η' l') hu.fix hu.mab_100
    (ξ := scale_transition_filtration D η l j η' l') (by
      rw [scale_transition_filtration, coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence]
      congr 1
      · exact residue_profile_congr D (measurable_bounded_transform (measurable_bounded_interval_profile η' l'))
          (fun i => (frame_vanishing_and_independence (hb.hp.ind_100 K.mea_102) i).fg_adjoin_and_is_transcendence_basis measurable_const)
          (fun i _ μ hμ => (indicator_integral_difference hb h' i hμ).1.symm) (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable
      · exact residue_profile_congr D (measurable_bounded_transform (measurable_bounded_on_fundamental_interval.const 0))
          (fun i => (frame_vanishing_and_independence (hb.hm.ind_100 K.mea_102) i).fg_adjoin_and_is_transcendence_basis measurable_const)
          (fun i _ μ hμ => (indicator_integral_difference hb h' i hμ).2.symm) (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable)
  set coordinate_values := prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1)
  set β : ℕ → ℕ → W.M.F := fun m N => disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j (exists_aeval_compatible_specialization η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have lift_single_coordinate_1 : ∀ m N, fiber_weight_condition_1 G 1 (finite_prime_weights {0, 1} (RationalSymplecticTransport η' l')) (β m N) := fun m N =>
    fiber_weight_condition_1.invariant_family_of_coefficient_bounds h hG (fun i => two_point_condition_rescale h hG h' hu.lift_single_coordinate_1 (m + i)) N
  have low : ∀ m N, isi_100 coordinate_values ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (β m N)) coordinate_values := fun m N => by
    rw [hβ, PrimeLinearModel.transfer_invariant_valuation_predicate, adjoint_local_model_bound h hG O.T fun i => mem_fiber_of_witness (two_point_condition_rescale h hG h' hu.lift_single_coordinate_1 (m + i))]
    exact bilinear_form_average (fun i => eventually_plane_integral_estimate h hG h' hb hu (m + i)) N
  have pairing_bound_of_geometric_decay : ∀ m N, dist (O.transfer_invariant_valuation_predicate (β m N)) coordinate_values ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [integral_product_bound_1 h, ← pair_norm_sq_eq_add_integral O h hG] at this
    rw [dist_sq_eq_symm_integral, transfer_preserves_size]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_loc_3 : ∀ m, Tendsto (fun N => O.transfer_invariant_valuation_predicate (β m N)) atTop (𝓝 coordinate_values) :=
      fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg)
        (fun N => Real.le_sqrt_of_sq_le (by nlinarith [pairing_bound_of_geometric_decay m N])) ε)
  have iso : ∀ {x y}, x ∈ local_model_submodule_2 G 1 → y ∈ local_model_submodule_2 G 1 → dist (O.transfer_invariant_valuation_predicate x) (O.transfer_invariant_valuation_predicate y) = dist x y :=
      fun hx hy =>
    (fiber_map_dist_and_add h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_loc_3 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_fiber_of_witness (lift_single_coordinate_1 0 _)) (mem_fiber_of_witness (lift_single_coordinate_1 0 _))] using this
  have eventually_one_le_weighted_norm_sq : Φ ∈ reduction_fiber_set G 1 {0, 1} (RationalSymplecticTransport η' l') :=
      mem_closure_of_tendsto lim (Eventually.of_forall (lift_single_coordinate_1 0))
  have transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Φ = coordinate_values := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_loc_3 0)
    simpa only [iso (mem_fiber_of_witness (lift_single_coordinate_1 0 _)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← transfer_invariant_valuation_predicate, iso (mem_fiber_of_witness (lift_single_coordinate_1 m _)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)] using
        tendsto_iff_dist_tendsto_zero.1 (h_loc_3 m))
  have on : supported_on_variables (prime_index_block p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_translate_dist_sq (p := p) (j := j) I
    refine (fixed_points_box_cone_is_closed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (average_pairing_and_variance _ N).2.2.2 _ ((fixed_points_box_cone_is_closed {γ}).1.clo_100 (fixed_points_box_cone_is_closed {γ}).2) fun i _ _ e => ?_
    exact e ▸ local_transform_support hu.fix _ (m + i) γ I hγ
        (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, eventually_one_le_weighted_norm_sq, transfer_invariant_valuation_predicate, on, le_antisymm ?_ (matrix_weight_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [pairing_bound_of_geometric_decay 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, mat_100 W (exists_aeval_compatible_specialization η' l') u = filtration_level_condition_bounded_filtration_map (relation_term_family p j 0 1) (local_filtration_transform j (exists_aeval_compatible_specialization η' l') u i) :=
        fun i => by
      rw [signed_indicator_eq_and_abs (prime_model_unit_interval_spec i) hu.fix, paired_index_condition_eq, local_filtration_transform]
    have cone := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (relation_term_family p j 0 1)
    have h₁ : isi_100 (mat_100 W (exists_aeval_compatible_specialization η' l') u) ^ 2 ≤ matrix_family_bilinear_form Φ (mat_100 W (exists_aeval_compatible_specialization η' l') u) :=
      bilinear_lower_bound_of_tendsto lim fun N => bilinear_form_average (fun i => by
          rw [pr (0 + i)]; exact (closed_cone_projection_spec cone.1 cone.2 _).2.1.ge) N
    have h₂ := (closed_cone_projection_spec cone.1 cone.2 (local_filtration_transform j (exists_aeval_compatible_specialization η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := eventually_plane_integral_estimate h hG h' hb hu 0
    rw [← filtration_level_condition_bounded_filtration_map, ← pr 0] at h₂
    rw [show prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1) = O.transfer_invariant_valuation_predicate Φ from transfer_invariant_valuation_predicate.symm, transfer_preserves_size,
      (fiber_map_dist_and_add h hG O.T (mem_fiber_of_witness (two_point_condition_rescale h hG h' hu.lift_single_coordinate_1 0)) (reduction_fiber_set.mem_fiber_of_mem_restriction eventually_one_le_weighted_norm_sq)).2.2] at h₃
    have h₄ := dist_sq_eq_symm_integral Φ (mat_100 W (exists_aeval_compatible_specialization η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg _)))).symm

end w_arith.E.PrimePowerResidues.CutOutInWeight_1

end

end

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues.CutOutInWeight_1
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis PrimeLocalAnalysis.PrimeIndexedMeasures
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l η' l' : ℝ} {D : CommonMeasureFamily W} {G : ReductionCompatible W j}
variable [K : MeasurableRealSet]

variable [W.IsDense] {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem TwoPointTestFunction.preserved_under_nonneg_shift (hΦ : TwoPointTestFunction O η' l' u Φ) : mem_polar_cone_1 Φ := by
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j 2
  have p₁ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') (measurable_bounded_interval_profile (p := p) η' l')
  have p₂ := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := RationalSymplecticTransport η' l') (measurable_bounded_on_fundamental_interval.const (p := p) 0)
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  have mab_100 : SquareCornerBounds Ξ Φ (scale_transition_filtration D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.supported_on_of_depends_on (joint_parameter_comparison (residue_profile_equivariant p₁).eqv (residue_profile_equivariant p₂).eqv g₀.eventually_norm_sub_fderiv_le_second_variable))).trans hΦ.mab_100
  simpa using mab_100.preserved_under_nonneg_shift R.adj_100 ((box_cone_of_compatible_pair R.adj_100).box _ (R.residue_profile_orthogonality D p₁ two_pos) _
      (R.residue_profile_orthogonality D p₂ one_lt_two))
    (polar_cone_add (residue_profile_equivariant p₁) (residue_profile_equivariant p₂) g₀.eventually_norm_sub_fderiv_le_second_variable) R.inv 0

include h hG
theorem TwoPointTestFunction.move (hΦ : TwoPointTestFunction O η' l' u Φ) (g : fib_100 p j) : lie_representation_of_adjoint_generation _ even_embedding g • Φ ∈ reduction_fiber_set G g {0, 1} (RationalSymplecticTransport η' l') ∧
    O.transfer_invariant_valuation_predicate (lie_representation_of_adjoint_generation _ even_embedding g • Φ) = prime_model_pair O η' l' (exists_fraction_of_adjoin_eq g 0) (exists_fraction_of_adjoin_eq g 1) ∧ (fiber_nilpotent_generators g 0 1).power_series_evaluation_condition (lie_representation_of_adjoint_generation _ even_embedding g • Φ) := by
  refine ⟨by simpa using reduction_fiber_set.move h hG hΦ.eventually_one_le_weighted_norm_sq g, ?_, by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, fiber_nilpotent_generators] using hΦ.on⟩
  rw [PrimeLinearModel.transfer_invariant_valuation_predicate, ← fiber_action_eq_lie_smul, ← O.T.smul_transfer_eq_transfer_smul, ← PrimeLinearModel.transfer_invariant_valuation_predicate, hΦ.transfer_invariant_valuation_predicate, prime_model_pair, prime_model_pair,
      ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 0),
    ← adjoint_equivariant_1 h hG g (reduce_lie_equations_ne_zero 1), ← O.map_step_move h hG (measurable_bounded_interval_profile η' l') g (reduce_lie_equations_ne_zero 0)]
  simp only [AdmissibleSubobjectAction.adjoint_sub_eq_smul_imaginary_unit, Fin_101.map_binary_sum, Fin_101.map_cone_smul]

theorem prime_model_pair_decomposition (i : ℕ) :
    prime_model_pair O η' l' (lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2)) (lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3)) ⊞₂ prime_model_pair O η' l' (lie_preservation_equations (2 * i + 2))
            (lie_preservation_equations (2 * i + 3)) =
      prime_model_pair O η' l' (lie_preservation_equations 0) (lie_preservation_equations 1) ⊞₂ prime_model_pair O η' l' (lie_preservation_equations (2 * i + 2)) (lie_preservation_equations (2 * i + 3)) := by
  have hψ := measurable_bounded_interval_profile (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have local_derivation_defect_le : ∀ {a b : weighted_polynomial_submodule_of_lattice_pairs p j}, reduce_finsupp_mod_prime a ≠ 0 → reduce_finsupp_mod_prime b ≠ 0 →
      O.Z.independence_condition (RationalSymplecticTransport η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.admissible_locus_structure.cone.smul _ _ (pair_add_of_nonzero_reductions O h hG ha hb)
  have ind := linear_independent_reduced_pair (fiber_index_of_nat p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have bounded_decomposition_of_component_bounds : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j), reduce_finsupp_mod_prime (lie_preservation_equations (2 * i + 2) : weighted_polynomial_submodule_of_lattice_pairs p j)] :=
    linear_independent_reduced_pair 1 (by omega)
  have V := lift_even_coordinate_sum (O := O) h hG (fiber_index_of_nat p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := lift_even_coordinate_sum (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.lifted_filtration_properties h j.le_succ).2.1
  have e := bilinear_sum_mono (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG) (equivariant_filtration_up_succ h hG).eqv (equivariant_filtration_up_succ h hG).eqv flat flat _ _
    ((general_position_of_ne_1 zero_ne_one).exi_114 (general_position_of_ne_1 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
        (disjoint_of_pairwise_ne (by omega))).eventually_norm_sub_fderiv_le_second_variable
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period] at V
  rw [prime_model_pair, prime_model_pair, prime_model_pair, mixed_sum_interchange hψ (local_derivation_defect_le (b₀ ▸ reduce_fiber_coordinate_ne_zero _ 0) (b₁ ▸ reduce_fiber_coordinate_ne_zero _ 1))
      (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) ind (i := 0) (by simp [reduce_finsupp_mod_prime_add, reduce_lie_equation])
          (by simp [reduce_lie_equation]),
    mixed_sum_interchange hψ (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) (local_derivation_defect_le (reduce_lie_equations_ne_zero _) (reduce_lie_equations_ne_zero _)) bounded_decomposition_of_component_bounds
        (i := 0)
      (by simp [reduce_lie_equation]) (by simp [reduce_lie_equation]), reduce_finsupp_mod_prime_add, O.Z.add_independent_shear_invariant hψ bounded_decomposition_of_component_bounds, ← smul_metric_cone_box,
          ← smul_metric_cone_box, V]
  exact congrArg₂ (fun x y => RationalSymplecticTransport η' l' • x ⊞₂ y) ((congrArg O.transfer_invariant_valuation_predicate e).trans V'.symm) rfl

theorem TwoPointTestFunction.flat (hΦ : TwoPointTestFunction O η' l' u Φ) (i : ℕ) :
    lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ =
    Φ ⊞₂ lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := paired_coordinate_update (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := paired_shear_apply (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 0 = lie_preservation_equations 0 + lie_preservation_equations (2 * i + 2) := by rw [normalize_nsmul, c₀, ← a₀]
  have e₁ : exists_fraction_of_adjoin_eq (fiber_index_right p j i * fiber_index_left p j i) 1 = lie_preservation_equations 1 + lie_preservation_equations (2 * i + 3) := by rw [normalize_nsmul, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (fiber_index_right p j i * fiber_index_left p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (fiber_index_left p j i)
  have disjoint_span_image_1 : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_loc_20820 := reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG (germ_pair_congr (g' := 1) c₀ c₁) m₂
  have sp : GermExpressionBound (fiber_index_of_nat p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      GermExpressionBound 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        exists_finite_eval_expansion (1 : fib_100 p j) hl
    have exists_residue_matrix_witness := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        exists_finite_eval_expansion (fiber_index_of_nat p j i) hl
    refine germ_span_eq_of_mutual_mem ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and,
          forall_eq] at one exists_residue_matrix_witness ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at exists_residue_matrix_witness
      exact ⟨⟨(Submodule.add_mem_iff_left _ exists_residue_matrix_witness.2.1).1 exists_residue_matrix_witness.1.1,
        (Submodule.add_mem_iff_left _ exists_residue_matrix_witness.2.2).1 exists_residue_matrix_witness.1.2⟩, exists_residue_matrix_witness.2⟩
  rw [← dist_eq_zero, ← (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.map_aeval_eq_zero_of_ker_le h hG sp (reduction_fiber_set.box h hG disjoint_span_image_1 m₃ m₄)))
      (reduction_fiber_set.mem_fiber_of_mem_restriction (reduction_fiber_set.box h hG disjoint_span_image_1 hΦ.eventually_one_le_weighted_norm_sq h_loc_20820))).1, (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction m₃) (reduction_fiber_set.mem_fiber_of_mem_restriction m₄)).2.1,
    (fiber_map_dist_and_add h hG O.T (reduction_fiber_set.mem_fiber_of_mem_restriction hΦ.eventually_one_le_weighted_norm_sq) (reduction_fiber_set.mem_fiber_of_mem_restriction h_loc_20820)).2.1, dist_eq_zero]
  change O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _ = O.transfer_invariant_valuation_predicate _ ⊞₂ O.transfer_invariant_valuation_predicate _
  rw [g₁, g₂, hΦ.transfer_invariant_valuation_predicate, e₀, e₁, c₀, c₁, prime_model_pair_decomposition h hG]

theorem TwoPointTestFunction.exists_base_coordinates_of_galois_stable_line (hΦ : TwoPointTestFunction O η' l' u Φ) : bou_100 (relation_term_family p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, nonproportional_of_distinct_unit_residues⟩ := exists_translate_dist_sq (p := p) (j := j) I
  replace nonproportional_of_distinct_unit_residues := nonproportional_of_distinct_unit_residues i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := paired_coordinate_update (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := swap_coordinate_pairs_spec (p := p) (j := j) i
  have ultrascale_bound_1 := general_position_of_ne_1 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, prime_power_lift_condition_reindex γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.reindex_eq_self_of_depends_on hI nonproportional_of_distinct_unit_residues.symm ultrascale_bound_1.exists_polynomial_relation_of_finrank_lt)
  have local_orbit_comparison := orbit_comparison_eq (g := fiber_index_left p j i) (by omega) c₂ c₃ c₄
  have cov' := orbit_comparison_eq (g := fiber_index_right p j i * fiber_index_left p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [normalize_nsmul, c₂]; exact a₂ 0 (by omega) (by omega))
        (by rw [normalize_nsmul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [normalize_nsmul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := even_form_action_compatible (fiber_index_left p j i) zero_ne_one
  have is' := even_form_action_compatible (fiber_index_right p j i * fiber_index_left p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [normalize_nsmul, normalize_nsmul, c₀, c₁, ← exists_fraction_of_adjoin_eq, ← exists_fraction_of_adjoin_eq, a₀, a₁, even_coordinate_form, even_coordinate_form, form_add_period, form_add_period] at is'
  have on : supported_on_variables (prime_index_block p j (2 * i + 2) (2 * i + 3)) (lie_representation_of_adjoint_generation _ even_embedding (fiber_index_left p j i) • Φ) :=
    eval_condition_iff_supported.1 ((FilteredNilpotentGenerators.relation_congr (is.symm.trans ultrascale_bound_1.is) local_orbit_comparison _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ = lie_representation_of_adjoint_generation _ even_embedding (fiber_index_right p j i * fiber_index_left p j i) • Φ :=
    orbit_preserving_action_fixed (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ exceptional_relation_invariance hI nonproportional_of_distinct_unit_residues (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box_add] at e
  rw [fixed, on γ I hI nonproportional_of_distinct_unit_residues, hΦ.flat h hG i] at e
  have off := hΦ.on.exists_common_exceptional_integer (W := W) (disjoint_of_pairwise_ne (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_translate_and_assoc (hΦ.preserved_under_nonneg_shift.g _) (eval_condition_iff_supported.2 on) (uniform_polynomial_criterion_iff.2 (off.g hI nonproportional_of_distinct_unit_residues))
      (uniform_polynomial_criterion_iff.2 off)).1,
    binary_sum_comm, ← e, binary_sum_comm, dist_self]

end w_arith.E.PrimePowerResidues.CutOutInWeight_1

end

end
