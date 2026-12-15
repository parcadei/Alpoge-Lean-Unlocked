module
public import P.TendstoOfFlatValuationTransfer_M15198
public import P.ExLeExpMul_M88908
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.AffineRelationSystem_M06503
public import P.EventuallyHomogeneousVanishingBound_M95445
public import P.EventuallyCountingScaleBounds_M94695
public import P.TendstoOfFlatValuationTransfer_M69479
public import P.EventuallyDistanceBoundOfRationality_M54252
public import P.SqrtLePrimeMeasureBound_M99457
public import P.ExLeExpMul_M20377
public import P.EventuallyExistsRatCombination_M97765
public import P.CoprimeSumHypotheses_M25981
public import P.PrimePowerModulusComparison_M34938

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.ResidueBasisLifts.prime_power_modulus_comparison {j : ℕ} (hj : j < n) (a' : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 7 * a' + 17 ≤ w_arith.ResidueBasisLifts.Ari_100.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = c + 192 ∧ (w_arith.ResidueBasisLifts.LieFactorIsomorphism d n C₀ j a c → w_arith.ResidueBasisLifts.triple_place_condition d n C₀ j a' C')) := by
  obtain ⟨r, a₁, h_arg_5657, h_arg_1518, hloc⟩ := w_arith.ResidueBasisLifts.eventual_tuple_closure_bound n h₀ (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C', h_arg_767, h_loc_14297⟩ := w_arith.ResidueBasisLifts.exists_prime_measure_bound (n := n) hA h₀ r 3 c (by omega) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    h,
    hloc,
    h_loc_14297,
    w_arith.ResidueBasisLifts.eventually_distance_bound_of_rationality (n := n) hA h₀ 4 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventual_tower_estimates n h₀,
    w_arith.ResidueBasisLifts.eventually_homogeneous_vanishing_bound n h₀,
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 C' (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_one_le_scaled_weight (a₁ + a' + 2) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_multiple_le 3 (a' + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hs h hloc h_loc_14297 hcop hper small blo_104 one inu_100 𝒮
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518 h_arg_767
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := choose_outside_small_exception shadow
  have hl := hs.eventually_lambda_pos
  obtain ⟨l', ne⟩ := exists_ne_factorial_exp_bound (s.hom_100 n C₀ (ex n (j + 1) + 1)) (sum_sq_norm_inner_matrix_mul_vec_eq (s.hom_100 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box_of_factorial_bound_ne (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _) ne
  have hXY := B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound n C₀ _) (s.two_le_homogeneous_vanishing_bound n C₀ _)
  obtain ⟨hX, hY, ind⟩ := uniform_pair_iff.1 hXY
  have hW : siegel_uniformization_1 (valuation_of_directional_difference B.X (exists_uniform_adjoint_residual_bound B.Y)) :=
    uniformization_of_indep hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, h_arg_3712⟩ := h_loc_14297 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (ex_le_exp_mul n j)) hy
  have eventually_distance_bound_of_rationality := hcop 𝒮 w _ _ (fun p => filtration_level_condition_bounded_filtration_map B.Y (s.lie_representation_of_adjoint_generation r • yo p B.X ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference B.X (exists_uniform_adjoint_residual_bound B.Y)))) hw le_rfl
    (by linarith [hs.parameter_le_twice_square])
  refine ⟨B.prime_exponent, w, hw, ((shadow.eve_100 h_arg_3712).eve_100 eventually_distance_bound_of_rationality).mono ?_ ?_⟩
  · linarith [hs.hundred_mul_succ_le a', hs.weighted_valuation_bound (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.scale_function_pos (a' + 1),
      hs.inverse_unit_intertwines_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, eve_101, mab_100⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo p B.X)) ≤ s.eval_append_rename_right (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow_mul_shift r, mul_assoc]
    exact mul_le_mul_of_nonneg_left mab_100 (pow_pos hs.prime_measure_estimate_pos r).le
  have h_loc_14947 := mul_le_mul_of_nonneg_right (hs.weighted_valuation_bound (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have h_loc_23411 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_loc_2265 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_loc_24295 := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh eve_101).mono (by linarith)) hXY (by linarith [hs.inverse_unit_weight_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.eval_append_rename_right (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [EquivariantResidueModel.dist_embedding_eq]
  exact hyh E hE
theorem _root_.w_arith.ResidueBasisLifts.exists_admissible_scale_index {j : ℕ} (hj : j < n) (a' : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 5 * a' + 17 ≤ w_arith.ResidueBasisLifts.Ari_100.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = c + 380 ∧ (w_arith.ResidueBasisLifts.triple_place_condition d n C₀ j a c → w_arith.ResidueBasisLifts.residue_measure_condition_2 d n C₀ j a c → w_arith.ResidueBasisLifts.CoprimeSumHypotheses d n C₀ j a' C')) := by
  obtain ⟨a₁, h_arg_5657, hloc⟩ := w_arith.ResidueBasisLifts.exists_box_vanishing_bound n h₀ (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C₁, h_arg_1518, height_bound_scaled_monomial⟩ := w_arith.ResidueBasisLifts.eventually_exists_rat_combination hA h₀ 4 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_767, hQ⟩ := w_arith.ResidueBasisLifts.rat_of_projective_point_conditions (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    h,
    h',
    hloc,
    height_bound_scaled_monomial,
    hQ,
    w_arith.ResidueBasisLifts.eventually_homogeneous_vanishing_bound n h₀,
    w_arith.ResidueBasisLifts.geometric_bound_of_generators n h₀,
    w_arith.ResidueBasisLifts.adjoint_residual_estimate_1 n h₀,
    w_arith.ResidueBasisLifts.one_le_valuation_coordinate_bound n (C₀ := C₀) (by omega),
    w_arith.ResidueBasisLifts.eventually_mul_pow_le_scale 1 (c + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_one_le_scaled_weight (a₁ + a' + 2) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_multiple_le 1 (a' + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))]
    with s hs h h' hloc height_bound_scaled_monomial hQ small lie_representation_subquotient hat base blo_104 one inu_100 𝒮
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518 h_arg_767
  set δ := s.eval_append_rename_right (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := choose_outside_small_exception shadow
  have hl := hs.eventually_lambda_pos
  have hq := s.two_le_homogeneous_vanishing_bound n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := exists_ne_factorial_exp_bound (s.hom_100 n C₀ 1) (sum_sq_norm_inner_matrix_mul_vec_eq (s.hom_100 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box_of_factorial_bound_ne hq (s.two_le_homogeneous_vanishing_bound n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (exists_uniform_adjoint_residual_bound B.Y) (lie_representation_subquotient 1 B.prime_exponent le_rfl)
    fun ω => (abs_residue_representative_le_modulus _ ω).trans (by exact_mod_cast homogeneous_bound_prod_pow base (one_le_exponent_1 n j))
  have h_loc_18329 := hG.smul hA s.height_one_prime_weight
  rw [hs.height_one_prime_weight, ← pow_succ'] at h_loc_18329
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.prime_measure_le_square, hs.t]
    linarith [hs.scaled_square_le_lambda_sq, hs.pow_le_span_bounded_monomials (show 2 ≤ 4 by omega), hs.one_le_relation_prime_pow 2]
  have hc := hs.pow_le_span_bounded_monomials (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, h_loc_559⟩ := height_bound_scaled_monomial y _ _ _ _ _ hy h_loc_18329 le_rfl (by linarith [hs.one_le_relation_prime_pow 4])
    (by linarith [hs.le_cube]) (by linarith [hs.le_cube])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.norm_pow_sub_pow_lt_one (show c + 1 < c + C₁ + 2 by omega), hs.norm_pow_sub_pow_lt_one (show C₁ < c + C₁ + 2 by omega),
      hs.one_le_relation_prime_pow (c + C₁ + 2)]
  have h_exists_152 : ∀ p, ∃ nonpos_of_binary_coordinates : (𝒮 p).W.M.F, bou_100 (exi_114 B.X B.Y) nonpos_of_binary_coordinates ∧ (AdjointInvariantProjector (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, prime_power_residue_family_condition s E₁ (exists_uniform_adjoint_residual_bound B.X) → prime_power_residue_family_condition s E₂ (exists_uniform_adjoint_residual_bound B.Y) →
        dist nonpos_of_binary_coordinates (yh p E₁ ⊞₂ s.height_one_prime_weight • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.eval_append_rename_right a₁ * s.lam → isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B nonpos_of_binary_coordinates)) ≤ s.eval_append_rename_right a₁ * s.lam →
        isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B nonpos_of_binary_coordinates))) ≤ s.eval_append_rename_right a₁ * s.lam → ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.box_residue) →
        dist (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B nonpos_of_binary_coordinates)) ((𝒮 p).T.q j E) ≤ s.eval_append_rename_right (a' + 1) * s.lam)) := fun p => by
    by_cases mid : AdjointInvariantProjector (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, bounded_parameter_set_at_zero _, fun h => absurd h mid⟩
  choose nonpos_of_binary_coordinates fix h_ne_208 using h_exists_152
  obtain ⟨w, hw, -, -, h_arg_3712⟩ := hQ 𝒮 B z _ nonpos_of_binary_coordinates hq (s.two_le_homogeneous_vanishing_bound n C₀ _) (small _ (ex_le_exp_mul n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.norm_pow_sub_pow_lt_one (show 4 < 5 by omega), hs.one_le_relation_prime_pow 4]) fix
  refine ⟨B.prime_level, w, hw, hol_101.mono (((shadow.eve_100 lift).eve_100 h_loc_559).eve_100 h_arg_3712) ?_ ?_⟩
  · linarith [hs.hundred_mul_succ_le a', hs.weighted_valuation_bound (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.scale_function_pos (a' + 1),
      hs.inverse_unit_intertwines_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, mab_100⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := h_ne_208 p mid
  obtain ⟨E₁, h_loc_9427⟩ := hat _ B.prime_level (Nat.le_add_left 1 _) p
  obtain ⟨E₂, h_loc_11752⟩ := hat 1 B.prime_exponent le_rfl p
  have hz₀ : dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h_loc_9427 h_loc_11752
    rw [← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, dist_comm] at h₁
    have h₂ := dist_translate_scaled_sum (A.map_105 p.1 y) (A.map_105 p.1 (s.height_one_prime_weight • G)) ((𝒮 p).exi_102 (yh p E₁))
      (s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E₂))
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, hs.height_one_prime_weight, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ h_loc_11752) hl.le
    linarith [mab_100 E₁ h_loc_9427, hs.inverse_unit_weight_le_one 4, dist_triangle4 (A.map_105 p.1 z) (A.map_105 p.1 y ⊞₂ A.map_105 p.1 (s.height_one_prime_weight • G))
      ((𝒮 p).exi_102 (yh p E₁) ⊞₂ s.height_one_prime_weight • (𝒮 p).exi_102 ((𝒮 p).T.G j E₂)) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p))]
  have h_loc_23411 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have h_loc_2265 := mul_le_mul_of_nonneg_right (hs.hundred_mul_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have h_loc_24295 := mul_le_mul_of_nonneg_right (hs.hundred_mul_succ_le a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.prime_power_lift_condition_reindex (locality_preserved (residue_generator_uniformization hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.transfer_eq j hj).eqv _ _ hE.1, ← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.relation_map_smul] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.w_arith.ResidueBasisLifts.exists_auxiliary_scale {j : ℕ} (hj : j < n) (a' : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : 2 * a' + 5 ≤ w_arith.ResidueBasisLifts.Ari_100.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ w_arith.ResidueBasisLifts.Ari_100.be → ∃ C' : ℕ, C' = c + 258 ∧ (w_arith.ResidueBasisLifts.CoprimeSumHypotheses d n C₀ j a c → w_arith.ResidueBasisLifts.residue_measure_condition_2 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, h_arg_5657, hloc⟩ := w_arith.ResidueBasisLifts.eventual_tuple_closure_condition n h₀ (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c h_loc_7519 => ?_⟩
  obtain ⟨C', h_arg_1518, h_loc_14297⟩ := w_arith.ResidueBasisLifts.exists_prime_measure_bound (n := n) hA h₀ r 5 c (by omega) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w_arith.ResidueBasisLifts.eventually_counting_scale_bounds,
    h,
    hloc,
    h_loc_14297,
    w_arith.ResidueBasisLifts.exists_integrable_prime_family (n := n) hA h₀ 1 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_homogeneous_vanishing_bound n h₀,
    w_arith.ResidueBasisLifts.eventually_integral_uniformization_tests n,
    w_arith.ResidueBasisLifts.eventually_one_le_scaled_weight (a' + 1) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scale_multiple_le 2 (a' + 1) (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)) (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s hs h hloc h_loc_14297 h_le_3629 small hG one inu_100 𝒮 V lie_representation_subquotient hV
  clear h_ne_zero_218 h_loc_7519 h_arg_5657 h_arg_1518
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.eventually_lambda_pos
  have hq := s.two_le_homogeneous_vanishing_bound n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := lie_representation_subquotient.1
  obtain ⟨g, l', scaled_box_comparison, move⟩ := reindex_generated_subspace (s.hom_100 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.transfer_eq j hj).eqv) (locality_preserved (residue_generator_uniformization hq l).1) g
  rw [show prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators _ l)) = exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators _ l') from congrArg exists_uniform_adjoint_residual_bound move] at lift'
  have hX := residue_generator_uniformization hq l'
  have ind := indep_of_disjoint_supports (depends_on_single_prime_index _ l') hI (Finset.disjoint_singleton_left.2 scaled_box_comparison)
  choose E₀ h_loc_16118 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind lie_representation_subquotient hV
  obtain ⟨w, hw, h_arg_3712⟩ := h_loc_14297 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) lie_representation_subquotient.1 (uniformization_of_indep hX ind) (small _ (ex_le_exp_mul n _))
    (hy.g hA g)
  have h_ne_zero_180 : s.height_one_prime_weight ≠ 0 := fun e => hl.ne' (by rw [← hs.height_one_prime_weight, e, NNReal.coe_zero])
  have iterate_upper_bound_add : CompatibleReductionLift 𝒮 (2 * s.eval_append_rename_right (a' + 1)) (5 * s.eval_append_rename_right (a' + 1)) (s.height_one_prime_weight⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine hol_101.mono (hol_101.eve_100 lift' h_arg_3712) (by linarith [hs.weighted_valuation_bound (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.map_105 p.1 (g • y)) ((𝒮 p).exi_102 ((𝒮 p).T.q j (E₀ p))) ≤ s.eval_append_rename_right (a' + 1) * s.lam := by
      rw [← hs.pow_mul_shift r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (h_loc_16118 p)) (pow_pos hs.prime_measure_estimate_pos r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist_embedding_eq, EquivariantResidueModel.map_nnreal_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := MetricCone.dist_smul_smul s.height_one_prime_weight (A.map_105 p.1 (s.height_one_prime_weight⁻¹ • w)) ((𝒮 p).exi_102 ((𝒮 p).T.G (j + 1) E))
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, smul_smul, mul_inv_cancel₀ h_ne_zero_180, one_smul, hs.height_one_prime_weight, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have exists_small_power_specialization := hs.scaled_evaluation_le_one a'.succ_pos
  obtain ⟨G, h_arg_11085, witt_matrix_coordinates⟩ := h_le_3629 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.norm_sq_and_integrability _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.equivariant_filtration_of_le _ hj).preserved_under_nonneg_shift E hE).mul_volume_ball_le_lintegral_of_circle_average⟩) lie_representation_subquotient (by linarith) (by linarith)
    (hw.smul hA s.height_one_prime_weight⁻¹) iterate_upper_bound_add
  refine ⟨G, h_arg_11085.mono le_rfl ?_, witt_matrix_coordinates.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.height_one_prime_weight]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.one_le_log_norm_discr_sum)
  all_goals linarith [hs.hundred_mul_succ_le a', hs.scale_function_pos (a' + 1), hs.inverse_unit_bound_pos 1]
end Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain
