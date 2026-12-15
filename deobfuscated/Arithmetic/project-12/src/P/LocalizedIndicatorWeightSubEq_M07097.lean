module

public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.EstimateAddLimitLeTranslate_M74262
import P.IntegrableAndPairingEqIntegral_M76341
import P.MeasureCoordinateEstimate_M88110
import P.EvalMemComplexityFiltration_M64247
import P.InfStepLeSumStep_M77897

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem degree_filtration_map_le {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (D : Data_1 M k) (D' : Data_1 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.adjoint_sub_eq_smul_imaginary_unit (D.z v)) (e : ℕ) : d.transfer_invariant_valuation_predicate _ (D.map_111 e) ≤ D'.map_111 e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.transfer_invariant_valuation_predicate _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (symmetric_power_matrix (D.g v) e).det := (det_symmetric_power_ne_zero (D.det v) e).isUnit
  rw [d.transfer_valuation_map (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact int_102.Sub.map_monomial_1 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.transfer_invariant_valuation_predicate _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data_1
variable (D : Data_1 M k)
theorem binary_monomial_pushforward (p : K × K) (a : ℝ) : (D.exi_107.exi_113 p).step a = (D.model_at_level (D.exists_common_coordinate_indexing a)).exi_113 p := rfl
private theorem model_fiber_succ (p : K × K) (j : ℕ) : (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j) = (D.model_at_level (j + 1)).exi_113 p := by
  rw [binary_monomial_pushforward, PolynomialIntegrals.coordinate_index_sub_nat]
theorem fiber_value_eq_of_criterion {p : K × K} (hp : D.uniform_polynomial_criterion p) : D.exi_107.exi_113 p = D.exi_113 p :=
  Mri_100.ext (funext fun a => by rw [binary_monomial_pushforward, D.fiber_eq_map_binary_monomial _ hp, D.step_eq_map_binary_monomial hp])
set_option linter.unusedVariables false in
theorem integral_filtration_at_infty {p : K × K} (hp : p ≠ 0) : is_bounded_integral_filtration (D.exi_107.exi_113 p) D.arithmetic_compatibility_of_three_comparisons := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [binary_monomial_pushforward, exists_common_coordinate_indexing, Int.ceil_intCast]
  · have := D.model_fiber_succ p (2 * D.arithmetic_compatibility_of_three_comparisons)
    rwa [PolynomialIntegrals.model_eq_top_of_large_level D (Nat.lt_succ_self _), SaturatedSiegelFamilyData.const_fiber,
      show (D.arithmetic_compatibility_of_three_comparisons - (2 * D.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = -D.arithmetic_compatibility_of_three_comparisons by push_cast; ring] at this
  · have : D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons + 1) = 0 := by
      rw [exists_common_coordinate_indexing, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [binary_monomial_pushforward, this, PolynomialIntegrals.model_zero_eq_bot, SaturatedSiegelFamilyData.const_fiber]
theorem finite_fiber_of_ne_zero {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (D.map_111 e) = ∑ j ∈ Finset.range e, Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) := by
  have pairing_bound_of_filtration_level : ∀ j, D.lie_representation_of_adjoint_generation (j + 1) = Fin_101.eta_100 (D.map_111 (j + 1)) - Fin_101.eta_100 (D.map_111 j) := fun _ => rfl
  simp only [model_fiber_succ, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq, pairing_bound_of_filtration_level]
  rw [Finset.sum_range_sub fun e => Fin_101.eta_100 (D.map_111 e), MatrixPolynomials.subspace_weight_empty_eq_zero, sub_zero]
theorem projection_weight_eq_sum_1 {p : K × K} (hp : p ≠ 0) : (D.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have hermite := D.weighted_sum_bound_2 0
  rw [zero_add, D.finite_fiber_of_ne_zero hp, ← (D.integral_filtration_at_infty hp).projection_coloring_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem sum_bound_of_nonzero_pair {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (D.map_111 (e + 1)) =
    (isi_100 (D.exi_107.exi_113 p) ^ 2 + (2 * D.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.arithmetic_compatibility_of_three_comparisons * (D.arithmetic_compatibility_of_three_comparisons + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  have first := (D.integral_filtration_at_infty hp).projection_coloring_eq
  have split : 2 * ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), ((2 * D.arithmetic_compatibility_of_three_comparisons : ℕ) - j : ℝ) * Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) =
      ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), (2 * (D.arithmetic_compatibility_of_three_comparisons - j : ℝ) - 1) * Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) +
        (2 * D.arithmetic_compatibility_of_three_comparisons + 1) * ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.finite_fiber_of_ne_zero hp, PolynomialIntegrals.sum_partial_sums_eq_weighted_sum]
  rw [(D.integral_filtration_at_infty hp).norm_sq_eq_step_sum, ← D.projection_weight_eq_sum_1 hp]
  linear_combination split / 2 - (2 * D.arithmetic_compatibility_of_three_comparisons + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem bounded_ratio_of_model {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : Tendsto
    (fun e : ℕ => Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) - (e - D.arithmetic_compatibility_of_three_comparisons) * 𝔟.exi_111) atTop (𝓝 (D.model_configuration_size 𝔟)) := by
  have exists_nonsingular_derivative_matrix := 𝔟.tendsto_finite_rank_measure_1 D.g D.det D.exists_uniform_weight_relation (fun v => 2 * D.R v) fun v => exists_common_integral_basis (D.z v) (D.R v)
  have lim := (exists_nonsingular_derivative_matrix.sub h.tendsto_of_controlled_product).sub_const (D.arithmetic_compatibility_of_three_comparisons * 𝔟.exi_111)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [rectangular_matrix_image_bound, ← Finset.mul_sum, arithmetic_compatibility_of_three_comparisons]
    push_cast
    ring
  · simp only [model_configuration_size, SaturatedSiegelFamilyData.matrix_action_weight, arithmetic_compatibility_of_three_comparisons, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem model_fiber_comparison {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {p : K × K} (hp : p ≠ 0) :
    D.model_configuration_size 𝔟 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 p)) (D.exi_107.exi_113 p) := by
  refine le_of_tendsto (D.bounded_ratio_of_model h) ((eventually_ge_atTop (2 * D.arithmetic_compatibility_of_three_comparisons)).mono fun e he => ?_)
  have linear_functional_bound_of_thresholds := PolynomialIntegrals.measure_eq_sum_range (D.integral_filtration_at_infty hp) (𝔟.exi_113 p) he
  simp only [model_fiber_succ, 𝔟.fiber_rank_eq hp] at linear_functional_bound_of_thresholds
  linarith [PolynomialIntegrals.model_rank_at_level D 𝔟 hp e]
private theorem level_valuation_estimate (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.model_at_level e).exi_113 p)) (D.exi_107.exi_113 p) = Fin_101.eta_100 (D.map_111 e) - (e - D.arithmetic_compatibility_of_three_comparisons) * D.lie_representation_of_adjoint_generation e := by
  have linear_functional_bound_of_thresholds := PolynomialIntegrals.measure_eq_sum_range (D.integral_filtration_at_infty hp) ((D.model_at_level e).exi_113 p) (Nat.le_add_left (2 * D.arithmetic_compatibility_of_three_comparisons) e)
  have low : ∑ j ∈ Finset.range e, Fin_101.eta_100 (M := M) ((D.model_at_level e).exi_113 p ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) =
      Fin_101.eta_100 (D.map_111 e) := by
    rw [D.finite_fiber_of_ne_zero hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.model_fiber_succ p j).trans_le (SaturatedSiegelFamilyData.fiber_bound_mono (PolynomialIntegrals.model_at_level_mono D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.model_at_level e).exi_113 p ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (e + j : ℕ)) = (D.model_at_level e).exi_113 p := fun j =>
    inf_eq_left.2 ((SaturatedSiegelFamilyData.fiber_bound_mono (PolynomialIntegrals.model_at_level_mono D (by omega)) p).trans_eq (D.model_fiber_succ p _).symm)
  simp only [Finset.sum_range_add, low, high, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at linear_functional_bound_of_thresholds
  push_cast at linear_functional_bound_of_thresholds
  linarith
theorem model_configuration_size_at_level (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.model_configuration_size (D.model_at_level e) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.model_at_level e).exi_113 p)) (D.exi_107.exi_113 p) := by
  refine (D.model_fiber_comparison (D.polynomial_measure_at_level_1 e) hp).antisymm
    (ge_of_tendsto (D.bounded_ratio_of_model (D.polynomial_measure_at_level_1 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : Fin_101.eta_100 (D.map_product_le_add_degree e (e + j)) ≤ Fin_101.eta_100 (M := M) ((D.model_at_level e).b (e + j) ⊓ D.map_111 (e + j)) :=
    Fin_101.subspace_measure_strict_mono.monotone (le_inf (D.degree_bound_le_of_le_1 he) (D.product_degree_le_filtration he))
  rw [level_measure_formula] at le
  rw [D.level_valuation_estimate e hp, polynomial_rank_eq]
  push_cast
  linarith
theorem configuration_size_add_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    D.model_configuration_size 𝔟 + D.model_configuration_size h_loc_9128 ≤ D.model_configuration_size (𝔟.polynomial_matrix_induction_step h_loc_9128) + D.model_configuration_size (𝔟.log_quadratic_bound h_loc_9128) := by
  refine le_of_tendsto_of_tendsto' ((D.bounded_ratio_of_model h).add (D.bounded_ratio_of_model h'))
    ((D.bounded_ratio_of_model (h.polynomial_matrix_induction_step h')).add (D.bounded_ratio_of_model (h.log_quadratic_bound h'))) fun e => ?_
  have sym_101 := Fin_101.weight_sup_add_weight_inf (M := M) (𝔟.b e ⊓ D.map_111 e) (h_loc_9128.b e ⊓ D.map_111 e)
  have join : Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e ⊔ h_loc_9128.b e ⊓ D.map_111 e) ≤
      Fin_101.eta_100 (M := M) ((𝔟.polynomial_matrix_induction_step h_loc_9128).b e ⊓ D.map_111 e) := Fin_101.subspace_measure_strict_mono.monotone
    (sup_le (inf_le_inf_right _ (SaturatedSiegelFamilyData.le_induction_step e)) (inf_le_inf_right _ (SaturatedSiegelFamilyData.right_le_polynomial_step e)))
  have meet : 𝔟.b e ⊓ D.map_111 e ⊓ (h_loc_9128.b e ⊓ D.map_111 e) = (𝔟.log_quadratic_bound h_loc_9128).b e ⊓ D.map_111 e := (inf_inf_distrib_right ..).symm
  rw [meet] at sym_101
  linear_combination join - sym_101 + (e - D.arithmetic_compatibility_of_three_comparisons) * SaturatedSiegelFamilyData.minor_rank_add h h'
theorem configuration_size_adjoint_bound {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (D' : Data_1 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.adjoint_sub_eq_smul_imaginary_unit (D.z v)) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : D.model_configuration_size 𝔟 ≤ D'.model_configuration_size (𝔟.siegel_value_le_of_polynomial_map d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.controlled_indicator_product_1 d h
  refine le_of_tendsto_of_tendsto' (D.bounded_ratio_of_model h) (D'.bounded_ratio_of_model fin) fun e => ?_
  rw [rk, arithmetic_compatibility_of_three_comparisons, arithmetic_compatibility_of_three_comparisons, hR, ← d.rank_transport_eq]
  refine sub_le_sub_right (Fin_101.subspace_measure_strict_mono.monotone (((d.transfer_invariant_valuation_predicate _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (MatrixPolynomials.le_transform_siegel_family (fun e => d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)) e) (degree_filtration_map_le d D D' hg hR hz e)
omit [Infinite K] in
private theorem configuration_size_step_formula (c : FixedPairDecomposition M) :
    Integrable (fun a => D.model_configuration_size (c.step a) - if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) ∧
      D.PolynomialGrowthFiltration c = ∫ a, (D.model_configuration_size (c.step a) - if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  have con := fun v => PolynomialIntegrals.integrable_step_sub_indicator_2 c (·.matrix_action_weight (D.g v) (D.z v) (D.R v))
    (by rw [PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v), Mri_100.residual_bot, bilinear_form_zero_left])
    ((PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v) ⊤).trans (Mri_100.pairing_top_eq _))
  have dg := PolynomialIntegrals.integrable_step_sub_indicator_2 c SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound _).2 (SaturatedSiegelFamilyData.const_condition_and_bound _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.model_configuration_size (c.step a) - if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) = fun a =>
      ∑ v, ((c.step a).matrix_action_weight (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) - (c.step a).coefficient_bound_of_algebraic_independence := by
    funext a
    rw [model_configuration_size, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem growth_filtration_pair_comparison (c : FixedPairDecomposition M) {p : K × K} (hp : p ≠ 0) : D.PolynomialGrowthFiltration c ≤ matrix_family_bilinear_form (c.exi_113 p) (D.exi_107.exi_113 p) := by
  obtain ⟨int, eq⟩ := D.configuration_size_step_formula c
  obtain ⟨is_integral_of_jet_coordinates, eq'⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral (c.exi_113 p) (D.exi_107.exi_113 p)
  rw [D.projection_weight_eq_sum_1 hp] at is_integral_of_jet_coordinates eq'
  rw [eq, eq']
  exact integral_mono int is_integral_of_jet_coordinates fun a => sub_le_sub_right (D.model_fiber_comparison (c.deg a) hp) _
theorem finite_conjugates_of_integral_tuple (c : FixedPairDecomposition M) : D.PolynomialGrowthFiltration c ≤ c.polynomial_measure_constant D.exi_107 :=
  ge_of_tendsto' (c.tendsto_bilinear_form_cofinite D.exi_107) fun s => D.growth_filtration_pair_comparison c (one_point_factor_ne_zero s)
theorem measure_constant_eq : D.PolynomialGrowthFiltration D.exi_107 = D.exi_107.polynomial_measure_constant D.exi_107 := by
  have hp := one_point_factor_ne_zero (K := K) OnePoint.infty
  rw [D.exi_107.invariant_eq_square hp, ← pairing_self_eq_norm_sq, (PolynomialIntegrals.integrable_and_pairing_eq_integral _ _).2, D.projection_weight_eq_sum_1 hp, (D.configuration_size_step_formula _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.model_configuration_size_at_level _ hp))
end Data_1
theorem pair_measure_le_sum_dist (D D' : Data_1 M k) (hg : D.g = D'.g) : D.exi_107.polynomial_measure_constant_1 D'.exi_107 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data_1 M k) (c : FixedPairDecomposition M), E.PolynomialGrowthFiltration c = ∑ v, c.estimate_of_single_depth_weight (E.g v) (E.z v) - c.coefficient_bound_of_algebraic_independence := fun E c => by
    simp only [Data_1.PolynomialGrowthFiltration, fun v => FixedPairDecomposition.estimate_eq_of_bounded_filtration (E.det v) c (E.int v)]
  have h₁ := D.finite_conjugates_of_integral_tuple D'.exi_107
  have h₂ := D'.finite_conjugates_of_integral_tuple D.exi_107
  have h₃ := D.measure_constant_eq
  have h₄ := D'.measure_constant_eq
  have exists_hermitian_quadratic_potential := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    FixedPairDecomposition.single_depth_weight_lipschitz (D.det v) D.exi_107 D'.exi_107 (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at exists_hermitian_quadratic_potential
  rw [PolynomialIntegrals.polynomial_measure_constant_symm] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact PolynomialIntegrals.sqrt_le_mul_sqrt (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) exists_hermitian_quadratic_potential)
theorem dist_eval_le_sum_dist (D D' : Data_1 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (pair_measure_le_sum_dist D D' hg)
  rw [dist_sq_eq_symm_integral, D.exi_107.invariant_eq_square hp, D'.exi_107.invariant_eq_square hp]
  linarith [D.exi_107.pair_measure_comparison D'.exi_107 hp]
theorem localized_indicator_weight_sub_eq (D : Data_1 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 p) y := by
  have step : ∀ S, ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (D.z v) ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (D.exi_107.exi_113 p) := fun S => by
    simpa only [Data_1.model_configuration_size, fun v => PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v), (SaturatedSiegelFamilyData.const_condition_and_bound S).2, sub_zero,
      SaturatedSiegelFamilyData.const_fiber] using D.model_fiber_comparison (SaturatedSiegelFamilyData.const_condition_and_bound S).1 hp
  simp only [matrix_family_pairing_comm _ y, Mri_100.integrable_and_pairing_eq_integral y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_centered_weighted_tail _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_centered_weighted_tail _) (y.integrable_centered_weighted_tail _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.projection_weight_eq_sum_1 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem pair_specialization_eq_sum (D : Data_1 M 2) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = D.z 0 ⊞₂ D.z 1 := by
  refine (Mri_100.sum_eq_of_projection_add (fun a b => ?_) (by rw [D.projection_weight_eq_sum_1 hp, Fin.sum_univ_two])).symm
  have := PolynomialIntegrals.sum_step_le_step_sum D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem fiber_eq_at_nonzero (D : Data_1 M 1) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = D.z 0 := by
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) (by rw [D.projection_weight_eq_sum_1 hp, Fin.sum_univ_one])).symm
  have := PolynomialIntegrals.sum_step_le_step_sum D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem fiber_value_eq_zero (D : Data_1 M 0) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = 0 := by
  have int : is_bounded_integral_filtration (D.exi_107.exi_113 p) 0 := D.integral_filtration_at_infty hp
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) (by simp [D.projection_weight_eq_sum_1 hp, Mri_100.projection_eq_zero_of_galois])).symm
  rw [Mri_100.zero_step]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.exi_107.exi_113 p).anti (by simpa using ha))
  · exact bot_le

end weighted_atlas_transform
end Ari_102
