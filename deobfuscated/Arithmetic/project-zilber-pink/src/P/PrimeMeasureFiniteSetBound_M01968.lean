module
public import P.UniformizationWeightedBound_M99739
public import P.MatrixSplittingShear_M71721
public import P.SubgroupWeightMidConcave_M31893
public import P.CubicSplittingHeightBounds_M52367
public import P.EquivariantFamilyBound_M66939
public import P.NonnegativeFamilyBoundAdd_M59085

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D)

private theorem dist_add_left_le_1 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := dist_translate_scaled_sum x y x y'
  simpa using h

private theorem residue_shift_increments {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (s : ZMod p) :
    projective_residue_weight OrthogonalMatrixSplitting n a c h_arg_9710 h_arg_7136 (s : OnePoint (ZMod p)) =
      sum_filtration_increments OrthogonalMatrixSplitting n a (fun o => h_arg_9710 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c h_arg_7136 := by
  simp only [Int.cast_natCast]
  rfl

private theorem prime_family_comparison {n : ℕ} {I₀ : Finset prime_measure_index} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {h_loc_230 ϱ : ℝ}
    (hH : theta_measure_condition OrthogonalMatrixSplitting n I₀ ![h_arg_9710, h_arg_7136] h_loc_230 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (h_le_7934 : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (h_arg_8808 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    measure_threshold_condition I₀ h_loc_230 (projective_residue_weight OrthogonalMatrixSplitting n a c h_arg_9710 h_arg_7136 (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc h_le_7934 h_arg_8808 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [residue_shift_increments]
  exact h

private theorem rescale_weight_spec {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e S k i₀ n om) :
    (fun i μ => scaled_weight_family t lam e om n i μ - e.toNNReal) = rescaled_weights t lam e om n ∧
      (fun i μ => rescale_weight_family t lam e om n i μ - e.toNNReal) = transform_weight t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := coordinate_family_bounds h
  obtain ⟨-, -, hx1, hx2⟩ := auxiliary_family_bounds h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.ramification_index_pos.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := scaled_coefficients_eq h hμ i
        obtain ⟨h_loc_23044, -, huX, -, -⟩ := hc hi
        have hpp := (analytic_differentiability_condition_24.initial_weight_eq (cubic_splitting_height_rescale h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, h_loc_23044, he, ← hpp]
        simp only [analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing]
        congr 1
        ring
      · have h1 : scaled_weight_family t lam e om n i μ = 0 := by simp [scaled_weight_family, optional_place_transition, hμ]
        have h2 : rescaled_weights t lam e om n i μ = 0 := by simp [rescaled_weights, optional_place_transition, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := scaled_coefficients_eq h hμ i
        obtain ⟨-, h_loc_9271, -, h_le_2871, -⟩ := hc hi
        have hpp := (analytic_differentiability_condition_24.initial_weight_eq (cubic_splitting_height_rescale h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, h_le_2871, h_loc_9271, he, ← hpp]
        simp only [analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing]
        congr 1
        ring
      · have h1 : rescale_weight_family t lam e om n i μ = 0 := by simp [rescale_weight_family, optional_place_transition, hμ]
        have h2 : transform_weight t lam e om n i μ = 0 := by simp [transform_weight, optional_place_transition, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem local_mean_square_projective_point {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e S k i₀ n om)
    {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) (s : OnePoint (ZMod p)) :
    PrimeLocalAnalysis.mat_100 W e.toNNReal (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 s) =
      projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 s := by
  obtain ⟨hu1, hu2, -, -⟩ := coordinate_family_bounds h
  have hc := equivariant_family_bound OrthogonalMatrixSplitting hu1 hu2 e.toNNReal (uniformization_projective_transform h_loc_23810 s).1
  obtain ⟨hX, hY⟩ := rescale_weight_spec h
  rw [hX, hY] at hc
  exact hc

private theorem sqrt_error_bound {M x η h_loc_230 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (parameter_pos_1 : 0 ≤ h_loc_230) (hxd : h_loc_230 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * h_loc_230 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have first_period_eq : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * h_loc_230 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem prime_measure_finite_set_bound (hw : pri_102) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e S k i₀ n om) {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η h_loc_230 ϱ : ℝ} (T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset prime_measure_index} {L L' : characteristic_locus → ℤ}
    (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) (hη : 0 ≤ η) (parameter_pos_1 : 0 ≤ h_loc_230) (h_le_4691 : h_loc_230 + 2 * η + ε₁ ≤ 1)
    (hH : theta_measure_condition OrthogonalMatrixSplitting n I₀ ![h_arg_9710, h_arg_7136] h_loc_230 ϱ) (h_loc_1054 : S + n + 2 ≤ ϱ)
    {G : Subgroup residue_coordinate_space} [Fintype G] (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) (w : scalar_extension_condition_1 p W.M)
    (measure_upper_bound : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + 1 ≤ M)
    (hpr : dist (Lift.subgroup_average G (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀))
        (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W I₀)) ≤ h_loc_230) :
    (subgroup_residue_weight I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂ witt_lift_matrix_condition W L) +
      subgroup_residue_weight I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂
          witt_lift_matrix_condition W L')) / 2 ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * matrix_family_bilinear_form T.β.η w + t * isi_100 w * (100 * M ^ 2 * √(h_loc_230 + 2 * η + ε₁)) := by
  have exc_101 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.ramification_index_pos.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.residue_dist_le OnePoint.infty)
  have hw0 : 0 ≤ isi_100 w := matrix_norm_nonneg w
  have h_le_5674 : 0 ≤ t * isi_100 w := mul_nonneg (by linarith) hw0
  have h_le_3447 : η ≤ 1 := by linarith
  have h_le_5075 : i₀ ≤ n := by
    have h_loc_809 : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.ramification_index_pos])
    have : (i₀ : ℝ) ≤ n := by linarith [h.measure_eq_of_bound]
    exact_mod_cast this
  have hom : nonnegative_function_family_bound n om :=
    ⟨h.concatenate_intervals.1, h.concatenate_intervals.2.1, h.concatenate_intervals.2.2.1, fun m hm => h.concatenate_intervals.2.2.2 m (le_trans h_le_5075 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.linear_count_le_log_cube]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have h_loc_5433 : S + n ≤ ϱ := by linarith
  have h_le_309 : S + n + 2 ≤ ϱ := h_loc_1054
  obtain ⟨hu1, hu2, -, -⟩ := coordinate_family_bounds h
  obtain ⟨-, -, hx1, hx2⟩ := auxiliary_family_bounds h
  obtain ⟨hA, hA', h_loc_9177, h_arg_588⟩ := PadicComplexRealization.root_weight_estimate OrthogonalMatrixSplitting hH hw h h_loc_5433 h_loc_23810
  obtain ⟨hB, hB'⟩ := PadicComplexRealization.valuation_matrix_sum_formula OrthogonalMatrixSplitting hw hom h_loc_23810
  obtain ⟨hl, hl'⟩ := PadicComplexRealization.weighted_product_prime_estimate OrthogonalMatrixSplitting hw h h_loc_23810
  obtain ⟨int_109, hZ'⟩ := PadicComplexRealization.siegel_uniformization_coordinates
  obtain ⟨hN, hN'⟩ := PadicComplexRealization.projection_test_approximation
  have h_le_5388 := PadicComplexRealization.uniform_pair_estimate OrthogonalMatrixSplitting hw h h_loc_23810 hM hn hnp hSM hη
  have abv_100 : 6 * η * M ^ 2 ≤ 6 * (h_loc_230 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have h_loc_10809 : ∀ s' : OnePoint (ZMod p), paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) -
      6 * (h_loc_230 + 2 * η) * M ^ 2 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 I₀)) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') :=
    fun s' => le_trans (by linarith) (h_le_5388 s')
  have dimension_eq := characteristic_locus_translate h_arg_9710 h_arg_7136 v
  have dimension_eq_1 : projective_direction_relation h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) h_arg_7136 := by
    have := characteristic_locus_translate h_arg_9710 h_arg_7136 (v + p)
    rwa [hcast] at this
  have h_loc_11407 : isi_100 (witt_lift_matrix_condition W PadicComplexRealization.coefficient_family_condition_1) ≤ M := by linarith
  have h_le_3863 : isi_100 (witt_lift_matrix_condition W PadicComplexRealization.residue_fiber_coordinates) ≤ M := by linarith
  have h_le_7180 : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) ≤ M := by linarith
  have h_mem_1688 : 0 ≤ h_loc_230 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := residue_pair_splitting_estimate OrthogonalMatrixSplitting hw h T hδ hM hn hnp hSM ht h_mem_1688 h_le_4691 hs dimension_eq (Z := PadicComplexRealization.coefficient_family_condition_1) int_109 hG w hA h_le_7180 h_loc_11407
    h_loc_10809 hθ
  have r2 := residue_pair_splitting_estimate OrthogonalMatrixSplitting hw h T hδ hM hn hnp hSM ht h_mem_1688 h_le_4691 hs dimension_eq_1 (Z := PadicComplexRealization.residue_fiber_coordinates) hZ' hG w hA' h_le_7180
    h_le_3863 h_loc_10809 hθ
  rw [hl] at r1
  rw [hl'] at r2
  have exists_eval_growth_lipschitz : ∀ (θ : ℝ≥0) (u u' : W.M.F), subgroup_residue_weight I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      subgroup_residue_weight I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * isi_100 w * dist u u' := by
    intro θ u u'
    have := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [exc_101] at this
    linarith
  have e1 := exists_eval_growth_lipschitz (1 / 2 + e.toNNReal)
    ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂ witt_lift_matrix_condition W L)
    ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂
      witt_lift_matrix_condition W (exi_114 PadicComplexRealization.E₁ PadicComplexRealization.R))
  have d1 := (dist_add_left_le_1 (sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂
    sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) _ _).trans PadicComplexRealization.mab_100
  rw [hB] at e1 d1
  have e2 := exists_eval_growth_lipschitz (1 / 2 + e.toNNReal)
    ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂ witt_lift_matrix_condition W L')
    ((sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂
      witt_lift_matrix_condition W (exi_114 (fun o => PadicComplexRealization.E₁ o + (p : ZMod (p ^ (n + 1))) * PadicComplexRealization.E₂ o) PadicComplexRealization.R'))
  have d2 := (dist_add_left_le_1 (sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂
    sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) _ _).trans PadicComplexRealization.valuation_aeval_lt_one_iff_specialize
  rw [hB'] at e2 d2
  have m := subgroup_weight_mid_concave (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG h_loc_9177 h_arg_588
    (1 / 2 + e.toNNReal)
  rw [PadicComplexRealization.residue_pair_mid_eq OrthogonalMatrixSplitting hw h h_loc_23810, exc_101] at m
  have f := exists_eval_growth_lipschitz (1 / 2 + e.toNNReal)
    (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)))
    (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀))
  have transfer_definable_iff_from_distinguished_model : dist (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)))
      (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) ≤ η := by
    refine (dist_add_left_le_1 _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul, dist_comm]
    have := PadicComplexRealization.projection_dist_le
    push_cast
    linarith [dist_nonneg (x := witt_lift_matrix_condition W (fin_110 I₀)) (y := witt_lift_matrix_condition W (fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)))]
  have hu0 := prime_family_comparison OrthogonalMatrixSplitting hH hu1 hu2 (fun i μ => (scale_parameters_le h i μ).2.2.2.2.1.trans h_le_309)
    (fun i μ => (scale_parameters_le h i μ).2.2.2.2.2.1.trans h_le_309) (v : ZMod p)
  have hx0 := prime_family_comparison OrthogonalMatrixSplitting hH hx1 hx2 (fun i μ => (scale_parameters_le h i μ).2.2.1.trans h_le_309)
    (fun i μ => (scale_parameters_le h i μ).2.2.2.1.trans h_le_309) (v : ZMod p)
  have hf := projection_weight_upper (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [exc_101] at hf
  have hIP : admissible_parameter (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p))) :=
    (FixedPairDecomposition.residue_weight_mem OrthogonalMatrixSplitting hu1 hu2 h_loc_23810 _).2.parameter_condition_of_local h_loc_23810.1
  have c := subgroup_average_distance_bound (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [local_mean_square_projective_point OrthogonalMatrixSplitting h h_loc_23810]; exact hx0) hpr
  rw [local_mean_square_projective_point OrthogonalMatrixSplitting h h_loc_23810, exc_101] at c
  have hlo_101 := sqrt_error_bound hM (by linarith : 0 ≤ h_loc_230 + 2 * η + ε₁) h_le_4691 hη parameter_pos_1 (by linarith)
  have key : t * isi_100 w * √(200 * M ^ 2 * (h_loc_230 + 2 * η + ε₁)) + 9 * (t * isi_100 w * h_loc_230) + 6 * (t * isi_100 w * η) ≤
      t * isi_100 w * (100 * M ^ 2 * √(h_loc_230 + 2 * η + ε₁)) := by
    calc _ = t * isi_100 w * (√(200 * M ^ 2 * (h_loc_230 + 2 * η + ε₁)) + 9 * h_loc_230 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo_101 h_le_5674
  have h_loc_7169 := mul_le_mul_of_nonneg_left d1 h_le_5674
  have h_loc_9581 := mul_le_mul_of_nonneg_left d2 h_le_5674
  have df' := mul_le_mul_of_nonneg_left transfer_definable_iff_from_distinguished_model h_le_5674
  linarith

end com_125
