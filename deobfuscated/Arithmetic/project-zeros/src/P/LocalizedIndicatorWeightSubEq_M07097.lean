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
  classical
  unfold Data_1.map_111
  refine le_iInf fun v => ((d.transfer_invariant_valuation_predicate _).mono (iInf_le _ v)).trans ?_
  have hu := (det_symmetric_power_ne_zero (D.det v) e).isUnit
  rw [d.transfer_valuation_map (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine int_102.Sub.map_monomial_1 _ ?_
  unfold deriv_eq_sum_of_weighted_sum
  exact le_iInf fun j => ((d.transfer_invariant_valuation_predicate _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace Data_1
variable (D : Data_1 M k)
theorem binary_monomial_pushforward (p : K × K) (a : ℝ) : (D.exi_107.exi_113 p).step a = (D.model_at_level (D.exists_common_coordinate_indexing a)).exi_113 p :=
  (D.exi_107.binary_row_image_bound p).step_eq_1 a
theorem fiber_value_eq_of_criterion {p : K × K} (hp : D.uniform_polynomial_criterion p) : D.exi_107.exi_113 p = D.exi_113 p :=
  Mri_100.ext (funext fun a => by rw [binary_monomial_pushforward, D.step_eq_map_binary_monomial hp, D.fiber_eq_map_binary_monomial _ hp])
set_option linter.unusedVariables false in
theorem integral_filtration_at_infty {p : K × K} (hp : p ≠ 0) : is_bounded_integral_filtration (D.exi_107.exi_113 p) D.arithmetic_compatibility_of_three_comparisons := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [binary_monomial_pushforward, binary_monomial_pushforward, exists_common_coordinate_indexing, exists_common_coordinate_indexing, Int.ceil_intCast]
  · rw [binary_monomial_pushforward, PolynomialIntegrals.model_eq_top_of_large_level D (by simp [exists_common_coordinate_indexing, Int.ceil_neg]; omega),
      SaturatedSiegelFamilyData.const_fiber]
  · rw [binary_monomial_pushforward, show D.exists_common_coordinate_indexing (D.arithmetic_compatibility_of_three_comparisons + 1) = 0 by simp [exists_common_coordinate_indexing], PolynomialIntegrals.model_zero_eq_bot,
      SaturatedSiegelFamilyData.const_fiber]
private theorem model_fiber_succ (p : K × K) (j : ℕ) :
    (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j) = (D.model_at_level (j + 1)).exi_113 p := by
  rw [binary_monomial_pushforward, PolynomialIntegrals.coordinate_index_sub_nat]
theorem finite_fiber_of_ne_zero {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    Fin_101.eta_100 (D.map_111 e) = ∑ j ∈ Finset.range e, Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) := by
  simp only [model_fiber_succ, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq, lie_representation_of_adjoint_generation, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => Fin_101.eta_100 (D.map_111 j)), MatrixPolynomials.subspace_weight_empty_eq_zero, sub_zero]
theorem projection_weight_eq_sum_1 {p : K × K} (hp : p ≠ 0) : (D.exi_107.exi_113 p).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have h := (D.integral_filtration_at_infty hp).projection_coloring_eq
  have h' := D.weighted_sum_bound_2 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.finite_fiber_of_ne_zero hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [arithmetic_compatibility_of_three_comparisons, Nat.cast_sum] at h
  linarith
theorem sum_bound_of_nonzero_pair {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (D.map_111 (e + 1)) =
    (isi_100 (D.exi_107.exi_113 p) ^ 2 + (2 * D.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average + D.arithmetic_compatibility_of_three_comparisons * (D.arithmetic_compatibility_of_three_comparisons + 1) * M.paired_integrals_eq_diagonal) / 2 := by
  have hI := D.integral_filtration_at_infty hp
  have h1 :=
    PolynomialIntegrals.sum_partial_sums_eq_weighted_sum (fun j => Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j))) (2 * D.arithmetic_compatibility_of_three_comparisons)
  simp only [← D.finite_fiber_of_ne_zero hp] at h1
  rw [h1, hI.norm_sq_eq_step_sum, ← D.projection_weight_eq_sum_1 hp]
  have h2 := hI.projection_coloring_eq
  have h3 : ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons),
        ((2 * D.arithmetic_compatibility_of_three_comparisons : ℕ) - j : ℝ) * Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) =
      (∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons),
          (2 * ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - j) - 1) * Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j)) +
        (2 * D.arithmetic_compatibility_of_three_comparisons + 1) *
          ∑ j ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem bounded_ratio_of_model {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : Tendsto
    (fun e : ℕ => Fin_101.eta_100 (M := M) (𝔟.b e ⊓ D.map_111 e) - (e - D.arithmetic_compatibility_of_three_comparisons) * 𝔟.exi_111) atTop (𝓝 (D.model_configuration_size 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.arithmetic_compatibility_of_three_comparisons := by rw [arithmetic_compatibility_of_three_comparisons, Finset.mul_sum]
  have hj := 𝔟.tendsto_finite_rank_measure_1 D.g D.det D.exists_uniform_weight_relation (fun v => 2 * D.R v) fun v => exists_common_integral_basis (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← rectangular_matrix_image_bound] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.arithmetic_compatibility_of_three_comparisons)]
  convert (hj.sub h.tendsto_of_controlled_product).sub_const (D.arithmetic_compatibility_of_three_comparisons * 𝔟.exi_111) using 1
  · funext e
    push_cast
    ring
  · simp only [model_configuration_size, SaturatedSiegelFamilyData.matrix_action_weight, Finset.sum_sub_distrib, ← Finset.sum_mul, arithmetic_compatibility_of_three_comparisons, Nat.cast_sum]
    ring_nf
theorem model_fiber_comparison {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {p : K × K} (hp : p ≠ 0) :
    D.model_configuration_size 𝔟 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 p)) (D.exi_107.exi_113 p) := by
  refine le_of_tendsto (D.bounded_ratio_of_model h) (eventually_atTop.2 ⟨2 * D.arithmetic_compatibility_of_three_comparisons, fun e he => ?_⟩)
  have h1 := PolynomialIntegrals.measure_eq_sum_range (D.integral_filtration_at_infty hp) (𝔟.exi_113 p) he
  have h2 := PolynomialIntegrals.model_rank_at_level D 𝔟 hp e
  simp only [model_fiber_succ, SaturatedSiegelFamilyData.fiber_rank_eq _ hp] at h1
  linarith
private theorem level_valuation_estimate (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.model_at_level e).exi_113 p)) (D.exi_107.exi_113 p) = Fin_101.eta_100 (D.map_111 e) - (e - D.arithmetic_compatibility_of_three_comparisons) * D.lie_representation_of_adjoint_generation e := by
  have h1 :=
    PolynomialIntegrals.measure_eq_sum_range (D.integral_filtration_at_infty hp) ((D.model_at_level e).exi_113 p) (n := e + 2 * D.arithmetic_compatibility_of_three_comparisons) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      Fin_101.eta_100 (M := M) ((D.model_at_level e).exi_113 p ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - i)) =
        Fin_101.eta_100 (M := M) ((D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - i)) := fun i hi => by
    rw [model_fiber_succ,
      inf_eq_right.2 (SaturatedSiegelFamilyData.fiber_bound_mono (PolynomialIntegrals.model_at_level_mono D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.arithmetic_compatibility_of_three_comparisons),
      Fin_101.eta_100 (M := M) ((D.model_at_level e).exi_113 p ⊓ (D.exi_107.exi_113 p).step (D.arithmetic_compatibility_of_three_comparisons - (e + i : ℕ))) =
        D.lie_representation_of_adjoint_generation e := fun i _ => by
    rw [model_fiber_succ, inf_eq_left.2 (SaturatedSiegelFamilyData.fiber_bound_mono (PolynomialIntegrals.model_at_level_mono D (by omega)) p),
      SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq]
  rw [Finset.sum_congr rfl h2, ← D.finite_fiber_of_ne_zero hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, polynomial_rank_eq] at h1
  push_cast at h1
  linarith
theorem model_configuration_size_at_level (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.model_configuration_size (D.model_at_level e) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.model_at_level e).exi_113 p)) (D.exi_107.exi_113 p) := by
  refine le_antisymm (D.model_fiber_comparison (D.polynomial_measure_at_level_1 e) hp) ?_
  rw [D.level_valuation_estimate e hp]
  refine ge_of_tendsto (D.bounded_ratio_of_model (D.polynomial_measure_at_level_1 e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.map_product_le_add_degree e (e + j) ≤ (D.model_at_level e).b (e + j) ⊓ D.map_111 (e + j) :=
    le_inf (D.degree_bound_le_of_le_1 (by omega)) (D.product_degree_le_filtration (by omega))
  have h2 := Fin_101.ratio_multiplier_mono h1
  rw [D.level_measure_formula] at h2
  rw [polynomial_rank_eq]
  push_cast
  linarith
theorem configuration_size_add_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) :
    D.model_configuration_size 𝔟 + D.model_configuration_size h_loc_9128 ≤ D.model_configuration_size (𝔟.polynomial_matrix_induction_step h_loc_9128) + D.model_configuration_size (𝔟.log_quadratic_bound h_loc_9128) := by
  refine le_of_tendsto_of_tendsto' ((D.bounded_ratio_of_model h).add (D.bounded_ratio_of_model h'))
    ((D.bounded_ratio_of_model (h.polynomial_matrix_induction_step h')).add (D.bounded_ratio_of_model (h.log_quadratic_bound h'))) fun e => ?_
  have hm := Fin_101.weight_sup_add_weight_inf (𝔟.b e ⊓ D.map_111 e) (h_loc_9128.b e ⊓ D.map_111 e)
  have h1 : 𝔟.b e ⊓ D.map_111 e ⊔ h_loc_9128.b e ⊓ D.map_111 e ≤ (𝔟.polynomial_matrix_induction_step h_loc_9128).b e ⊓ D.map_111 e :=
    sup_le (inf_le_inf_right _ (SaturatedSiegelFamilyData.le_iff_pointwise.1 SaturatedSiegelFamilyData.le_induction_step e))
      (inf_le_inf_right _ (SaturatedSiegelFamilyData.le_iff_pointwise.1 SaturatedSiegelFamilyData.right_le_polynomial_step e))
  have h2 : 𝔟.b e ⊓ D.map_111 e ⊓ (h_loc_9128.b e ⊓ D.map_111 e) = (𝔟.log_quadratic_bound h_loc_9128).b e ⊓ D.map_111 e := by
    show _ = 𝔟.b e ⊓ h_loc_9128.b e ⊓ D.map_111 e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.arithmetic_compatibility_of_three_comparisons) * (𝔟.polynomial_matrix_induction_step h_loc_9128).exi_111 + ((e : ℝ) - D.arithmetic_compatibility_of_three_comparisons) * (𝔟.log_quadratic_bound h_loc_9128).exi_111 =
      ((e : ℝ) - D.arithmetic_compatibility_of_three_comparisons) * 𝔟.exi_111 + ((e : ℝ) - D.arithmetic_compatibility_of_three_comparisons) * h_loc_9128.exi_111 := by
    rw [← mul_add, ← mul_add, SaturatedSiegelFamilyData.minor_rank_add h h']
  rw [h2] at hm
  linarith [Fin_101.ratio_multiplier_mono h1]
theorem configuration_size_adjoint_bound {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (D' : Data_1 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.adjoint_sub_eq_smul_imaginary_unit (D.z v)) {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) : D.model_configuration_size 𝔟 ≤ D'.model_configuration_size (𝔟.siegel_value_le_of_polynomial_map d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.controlled_indicator_product_1 d h
  have h_loc_4634 : D'.arithmetic_compatibility_of_three_comparisons = D.arithmetic_compatibility_of_three_comparisons := by simp [arithmetic_compatibility_of_three_comparisons, hR]
  refine le_of_tendsto_of_tendsto' (D.bounded_ratio_of_model h) (D'.bounded_ratio_of_model hf) fun e => ?_
  rw [hrk, h_loc_4634]
  have hs : d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e) ≤ (𝔟.siegel_value_le_of_polynomial_map d).b e :=
    MatrixPolynomials.le_transform_siegel_family (fun e => d.transfer_invariant_valuation_predicate (Fin e) (𝔟.b e)) e
  have h1 : d.transfer_invariant_valuation_predicate _ (𝔟.b e ⊓ D.map_111 e) ≤ (𝔟.siegel_value_le_of_polynomial_map d).b e ⊓ D'.map_111 e :=
    ((d.transfer_invariant_valuation_predicate _).mono.map_inf_le _ _).trans (inf_le_inf hs (degree_filtration_map_le d D D' hg hR hz e))
  linarith [Fin_101.ratio_multiplier_mono h1, d.rank_transport_eq _ (𝔟.b e ⊓ D.map_111 e)]
omit [Infinite K] in
private theorem configuration_size_step_formula (c : FixedPairDecomposition M) :
    Integrable (fun a => D.model_configuration_size (c.step a) - if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) ∧
      D.PolynomialGrowthFiltration c = ∫ a, (D.model_configuration_size (c.step a) - if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).matrix_action_weight (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0 := fun v =>
    PolynomialIntegrals.integrable_step_sub_indicator_2 c (fun 𝔟 : SaturatedSiegelFamilyData M => 𝔟.matrix_action_weight (D.g v) (D.z v) (D.R v))
      ((PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v) ⊥).trans
        (by rw [Mri_100.residual_bot, bilinear_form_zero_left]))
      ((PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v) ⊤).trans (Mri_100.pairing_top_eq _))
  have hd : Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence := by
    simpa using
      PolynomialIntegrals.integrable_step_sub_indicator_2 c SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound ⊥).2 (SaturatedSiegelFamilyData.const_condition_and_bound ⊤).2
  have he : ∀ a, D.model_configuration_size (c.step a) - (if a < 0 then ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) =
      ∑ v, ((c.step a).matrix_action_weight (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).mul_volume_ball_le_lintegral_of_circle_average else 0) -
        (c.step a).coefficient_bound_of_algebraic_independence := by
    intro a
    split_ifs <;> simp [model_configuration_size, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem growth_filtration_pair_comparison (c : FixedPairDecomposition M) {p : K × K} (hp : p ≠ 0) :
    D.PolynomialGrowthFiltration c ≤ matrix_family_bilinear_form (c.exi_113 p) (D.exi_107.exi_113 p) := by
  obtain ⟨hi, he⟩ := D.configuration_size_step_formula c
  obtain ⟨hi', lie_bracket_eq_zero_of_ne⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral (c.exi_113 p) (D.exi_107.exi_113 p)
  rw [D.projection_weight_eq_sum_1 hp] at hi' lie_bracket_eq_zero_of_ne
  rw [he, lie_bracket_eq_zero_of_ne]
  refine integral_mono hi hi' fun a => ?_
  simp only [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1]
  exact sub_le_sub_right (D.model_fiber_comparison (c.deg a) hp) _
theorem finite_conjugates_of_integral_tuple (c : FixedPairDecomposition M) : D.PolynomialGrowthFiltration c ≤ c.polynomial_measure_constant D.exi_107 :=
  ge_of_tendsto' (FixedPairDecomposition.tendsto_bilinear_form_cofinite c D.exi_107) fun s => D.growth_filtration_pair_comparison c (one_point_factor_ne_zero s)
theorem measure_constant_eq : D.PolynomialGrowthFiltration D.exi_107 = D.exi_107.polynomial_measure_constant D.exi_107 := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.finite_conjugates_of_integral_tuple _) (le_of_eq ?_)
  rw [FixedPairDecomposition.invariant_eq_square _ hp, ← pairing_self_eq_norm_sq, (D.configuration_size_step_formula _).2,
    (PolynomialIntegrals.integrable_and_pairing_eq_integral _ _).2, D.projection_weight_eq_sum_1 hp]
  congr 1
  funext a
  rw [binary_monomial_pushforward, ← D.model_configuration_size_at_level _ hp]
  rfl
end Data_1
theorem pair_measure_le_sum_dist (D D' : Data_1 M k) (hg : D.g = D'.g) : D.exi_107.polynomial_measure_constant_1 D'.exi_107 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : FixedPairDecomposition M, D.PolynomialGrowthFiltration c = ∑ v, c.estimate_of_single_depth_weight (D.g v) (D.z v) - c.coefficient_bound_of_algebraic_independence := fun c => by
    rw [Data_1.PolynomialGrowthFiltration, Finset.sum_congr rfl fun v _ => (FixedPairDecomposition.estimate_eq_of_bounded_filtration (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : FixedPairDecomposition M, D'.PolynomialGrowthFiltration c = ∑ v, c.estimate_of_single_depth_weight (D.g v) (D'.z v) - c.coefficient_bound_of_algebraic_independence := fun c => by
    rw [Data_1.PolynomialGrowthFiltration,
      Finset.sum_congr rfl fun v _ => (FixedPairDecomposition.estimate_eq_of_bounded_filtration (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    FixedPairDecomposition.single_depth_weight_lipschitz (D.det v) D.exi_107 D'.exi_107 (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.exi_107 ▸ D.finite_conjugates_of_integral_tuple D'.exi_107
  have a2 := hD' D.exi_107 ▸ D'.finite_conjugates_of_integral_tuple D.exi_107
  have a3 := hD D.exi_107 ▸ D.measure_constant_eq
  have le_one_sub_inv_mul := hD' D'.exi_107 ▸ D'.measure_constant_eq
  have hc := PolynomialIntegrals.polynomial_measure_constant_symm D.exi_107 D'.exi_107
  unfold FixedPairDecomposition.polynomial_measure_constant_1 at hs ⊢
  exact PolynomialIntegrals.sqrt_le_mul_sqrt (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem dist_eval_le_sum_dist (D D' : Data_1 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (pair_measure_le_sum_dist D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_symm_integral, ← FixedPairDecomposition.invariant_eq_square _ hp, ← FixedPairDecomposition.invariant_eq_square _ hp]
  linarith [FixedPairDecomposition.pair_measure_comparison D.exi_107 D'.exi_107 hp]
theorem localized_indicator_weight_sub_eq (D : Data_1 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (D.z v) ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (D.exi_107.exi_113 p) := fun S => by
    have := D.model_fiber_comparison (SaturatedSiegelFamilyData.const_condition_and_bound S).1 hp
    rwa [Data_1.model_configuration_size, (SaturatedSiegelFamilyData.const_condition_and_bound S).2, sub_zero, SaturatedSiegelFamilyData.const_fiber,
      Finset.sum_congr rfl fun v _ => PolynomialIntegrals.const_model_transform_eq (D.det v) (D.int v) S] at this
  have wed_100 := fun v => PolynomialIntegrals.integrable_and_pairing_eq_integral y (D.z v)
  obtain ⟨hi, he⟩ := PolynomialIntegrals.integrable_and_pairing_eq_integral y (D.exi_107.exi_113 p)
  rw [matrix_family_pairing_comm, he, Finset.sum_congr rfl fun v _ => (matrix_family_pairing_comm _ _).trans (wed_100 v).2,
    ← integral_finsetSum _ fun v _ => (wed_100 v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (wed_100 v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.projection_weight_eq_sum_1 hp]
  split_ifs <;> simp <;> linarith
theorem pair_specialization_eq_sum (D : Data_1 M 2) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = D.z 0 ⊞₂ D.z 1 := by
  refine (Mri_100.sum_eq_of_projection_add (fun a b => ?_) ?_).symm
  · have h := PolynomialIntegrals.sum_step_le_step_sum D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.projection_weight_eq_sum_1 hp, Fin.sum_univ_two]
theorem fiber_eq_at_nonzero (D : Data_1 M 1) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = D.z 0 := by
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_).symm
  · simpa using PolynomialIntegrals.sum_step_le_step_sum D (fun _ => a) p
  · rw [D.projection_weight_eq_sum_1 hp, Fin.sum_univ_one]
theorem fiber_value_eq_zero (D : Data_1 M 0) (p : K × K) (hp : p ≠ 0) : D.exi_107.exi_113 p = 0 := by
  have hI := D.integral_filtration_at_infty hp
  rw [show D.arithmetic_compatibility_of_three_comparisons = 0 by simp [Data_1.arithmetic_compatibility_of_three_comparisons]] at hI
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_).symm
  · rw [Mri_100.zero_step]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.exi_107.exi_113 p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.projection_weight_eq_sum_1 hp, Mri_100.projection_eq_zero_of_galois]
    simp
end weighted_atlas_transform
end Ari_102
