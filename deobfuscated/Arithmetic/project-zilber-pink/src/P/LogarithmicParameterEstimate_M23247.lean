module
public import P.ScalarExtensionEstimates_M95462
public import P.PolynomialNormApproximation_M48122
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

theorem logarithmic_parameter_estimate_1 {t lam e RootCorootAxioms : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om)
    {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n))
    (hF : ∀ v ∈ N, projective_direction_relation h_arg_9710 h_arg_7136 v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, admissible_parameter (y v))
    (B : OnePoint (ZMod p) → FilteredNilpotentGenerators) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L v) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' v)) ⊞₂ y v) ⊞₂
      (analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e).toNNReal • (B v).exi_106 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((projective_scalar_extension N z).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) (perturbed_bound e om) h_arg_9710 h_arg_7136 ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (isi_100 (projective_scalar_extension N z) ^ 2 - lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) +
        sum_100 p n (perturbed_bound e om) (perturbed_bound e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p with hR
  set G := sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om) with hG
  set combine_algebra_blocks := paired_integrals_eq_diagonal p n (rescaled_error_bound t lam e om) + paired_integrals_eq_diagonal p n (perturbed_bound e om) with hmb
  set exists_rational_intertwiner_of_weight_vanishing := analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e with h_loc_3150
  have ht : 0 < t := h.prime_measure_estimate_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have homogeneous_pred : 0 < lam := by rw [h.log_node_product_eq_sum]; positivity
  have h_loc_17464 : 0 ≤ exists_rational_intertwiner_of_weight_vanishing := by rw [h_loc_3150, analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing]; linarith [h.ramification_index_pos]
  have h_loc_455 : exists_rational_intertwiner_of_weight_vanishing ≤ 1 := by rw [h_loc_3150, analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing]; linarith [h.linear_count_le_log_cube]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ homogeneous_pred.le
  have h_loc_2794 : ((exists_rational_intertwiner_of_weight_vanishing.toNNReal : ℝ≥0) : ℝ) = exists_rational_intertwiner_of_weight_vanishing := Real.coe_toNNReal _ h_loc_17464
  obtain ⟨h_le_2865, hsY⟩ := induction_family_bounds h
  set x0 := projective_residue_weight OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) (perturbed_bound e om) h_arg_9710 h_arg_7136 ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : isi_100 x0 ^ 2 = G := Cone.FixedPairDecomposition.quadratic_form_add_of_orthogonal OrthogonalMatrixSplitting h_le_2865 hsY h_loc_23810 _
  have hne_106 : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt hne_106
  have hnx : isi_100 x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (MetricCone.matrix_norm_nonneg _)]
  have h_mem_1607 : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have ind_103 : ∀ u ∈ N, ∀ v : OnePoint (padic_matrix_set_transform p),
      TranscendentalParameter.estimate_of_single_depth_weight v (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u))) T.b.η -
          t * exists_rational_intertwiner_of_weight_vanishing * (combine_algebra_blocks + δ) ≤
        TranscendentalParameter.estimate_of_single_depth_weight v (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u)) ⊞₂ y u) ⊞₂
          exists_rational_intertwiner_of_weight_vanishing.toNNReal • (B u).exi_106 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [MetricCone.smul_metric_cone_box t.toNNReal ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u)) ⊞₂ y u),
      MetricCone.smul_metric_cone_box t.toNNReal (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u)) (y u)]
    have e1 := TranscendentalParameter.estimate_add_limit_le_translate T.b.η v
      (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • exists_rational_intertwiner_of_weight_vanishing.toNNReal • (B u).exi_106 W)
    have e2 := TranscendentalParameter.estimate_add_limit_le_translate T.b.η v
      (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om (L' u))) (t.toNNReal • y u)
    rw [TranscendentalParameter.filtration_transform_smul, MetricCone.bilinear_form_smul_left, hT] at e2
    rw [TranscendentalParameter.filtration_transform_smul, TranscendentalParameter.filtration_transform_smul, MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left, hT, h_loc_2794] at e1
    have h1 : 0 ≤ t * matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * exists_rational_intertwiner_of_weight_vanishing * (-paired_integrals_eq_diagonal p n (rescaled_error_bound t lam e om) - paired_integrals_eq_diagonal p n (perturbed_bound e om) - δ) ≤
        t * exists_rational_intertwiner_of_weight_vanishing * matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ ((B u).exi_106 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le h_loc_17464)
    rw [hmb]
    linarith
  set scaled_pair_sum : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L u) ⊞₂
    sum_filtration_increments OrthogonalMatrixSplitting n om (L' u)) ⊞₂ y u) ⊞₂ exists_rational_intertwiner_of_weight_vanishing.toNNReal • (B u).exi_106 W) with outside_exceptional_primes
  have valuation_transfer_of_weights := T.disjoint_card_consequence N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, TranscendentalParameter.estimate_of_single_depth_weight v (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L (Function.invFun R v)) ⊞₂
        sum_filtration_increments OrthogonalMatrixSplitting n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * exists_rational_intertwiner_of_weight_vanishing * (combine_algebra_blocks + δ) ≤
      ∑ v ∈ N.map R, TranscendentalParameter.estimate_of_single_depth_weight v (scaled_pair_sum (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v wed_100 => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
    rw [hinv]
    exact ind_103 u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have prime_condition_of_integral_matrix : (k : ℝ) * (t * exists_rational_intertwiner_of_weight_vanishing * (combine_algebra_blocks + δ)) = lam * exists_rational_intertwiner_of_weight_vanishing * (combine_algebra_blocks + δ) := by rw [h.log_node_product_eq_sum]; ring
  have exists_weighted_homogeneous_monic_relation : lam * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ) ≤ TranscendentalParameter.PolynomialGrowthFiltration (N.map R) (fun v => scaled_pair_sum (Function.invFun R v)) T.b.η := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration at valuation_transfer_of_weights ⊢
    rw [← h_loc_3150, ← hmb] at valuation_transfer_of_weights
    linarith
  set ξ := lam.toNNReal • T.b.η with h_arg_10529
  have hξ : ξ.transcendental_parameter_condition := T.b.frobenius_scaling_of_admissible.smul _
  have hfb : dist (T.b.η.exi_113 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.residue_dist_le _
  have h_loc_13935 : isi_100 T.b.η ≤ s + ε₁ := by
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [MetricCone.isi_100]
    linarith [dist_triangle (T.b.η.exi_113 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have h_le_2655 : isi_100 ξ ≤ lam * (s + ε₁) := by
    rw [h_arg_10529, MetricCone.gauss_valuation_smul, hL]
    exact mul_le_mul_of_nonneg_left h_loc_13935 homogeneous_pred.le
  have hx : dist (ξ.exi_113 (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [h_arg_10529, TranscendentalParameter.polynomial_criterion_smul, MetricCone.dist_smul_smul, hL]
    exact mul_le_mul_of_nonneg_left hfb homogeneous_pred.le
  have hD : lam ^ 2 * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ) ≤ TranscendentalParameter.PolynomialGrowthFiltration (N.map R) (fun v => scaled_pair_sum (Function.invFun R v)) ξ := by
    rw [h_arg_10529, TranscendentalParameter.polynomial_growth_smul, hL]
    have := mul_le_mul_of_nonneg_left exists_weighted_homogeneous_monic_relation homogeneous_pred.le
    calc lam ^ 2 * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ) = lam * (lam * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ)) := by ring
      _ ≤ _ := this
  have hn : isi_100 ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + exists_rational_intertwiner_of_weight_vanishing * δ) := by
    have h1 : isi_100 ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (MetricCone.matrix_norm_nonneg _) h_le_2655 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - exists_rational_intertwiner_of_weight_vanishing * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + exists_rational_intertwiner_of_weight_vanishing * δ) := by
      rw [← hsG]; ring
    linarith
  have h_loc_20426 : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (scaled_pair_sum (Function.invFun R v)) ≤ t * η := by
    intro v wed_100
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 wed_100
    rw [hinv]
    exact hz u hu
  have key := polynomial_norm_approximation p (N.map R) (fun v => z (Function.invFun R v)) (fun v => scaled_pair_sum (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn h_loc_20426 hx
  rw [Cone.projective_scalar_extension, ← hR, finite_fiber_map_eq_modification]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * isi_100 ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.log_node_product_eq_sum]; ring]
    exact mul_le_mul_of_nonneg_left h_le_2655 (mul_nonneg homogeneous_pred.le hη)
  have hb1 : exists_rational_intertwiner_of_weight_vanishing * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right h_loc_455 hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left h_mem_1607 hε₀
  have h_mem_2364 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have h_loc_15306 : η * s ≤ η * M := mul_le_mul_of_nonneg_left h_mem_1607 hη
  have h_le_8493 : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have h_loc_13604 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have h_le_5509 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have h_loc_19016 : 4 * ε₁ + 4 * (exists_rational_intertwiner_of_weight_vanishing * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left h_loc_19016 (sq_nonneg lam)
  linarith

end com_125
