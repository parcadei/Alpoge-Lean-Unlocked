module
public import P.ScalarExtensionEstimates_M95462
public import P.BoundedParameterSetFamily_M14013
public import P.SuccessiveMeasureBounds_M36440
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.IntegralComparison_M02280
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

def projective_profile_term (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in ima_100 p,
    (1 / 2 : ℝ) * (((fin_112 N (fun _ i ν => t.toNNReal * (rescaled_weights t lam e om n i ν - transform_weight t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((projective_family_weight N (fun _ i ν => t.toNNReal * (rescaled_weights t lam e om n i ν - transform_weight t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂rea_101 p

theorem projective_combination_relation {n : ℕ} (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    projective_direction_relation E₁ E₂ w (projective_linear_combination E₁ E₂ w) (projective_cases E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [projective_linear_combination, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    · funext ω
      simp [projective_cases, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [projective_linear_combination, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    · funext ω
      simp [projective_cases, polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]

theorem smul_preserves_family_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem inner_product_bound_comm (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : sum_100 p n a b = sum_100 p n b a := by
  unfold sum_100
  exact Finset.sum_congr rfl fun i _ => PrimeMeasureComparison.mean_square_limit_compatible fun μ _ => mul_comm _ _

theorem inner_product_bound_add {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c) :
    sum_100 p n (fun i μ => a i μ + b i μ) c = sum_100 p n a c + sum_100 p n b c := by
  unfold sum_100
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨block_fractional_action, h_loc_7283⟩ := hb.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  exact PrimeMeasureComparison.profile_pairing_add (ha.1 i) ⟨Dua_101, fun μ => h_le_6021 i μ⟩ (hb.1 i) ⟨block_fractional_action, fun μ => h_loc_7283 i μ⟩ (hc.1 i)
    ⟨Int_101, fun μ => hBc i μ⟩

theorem prime_pairing_quadratic_expansion {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ ima_100 p, g μ ≤ f μ) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p f) + pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p g) =
      pri_101 p (com_125.mat_100 p (f + g)) (com_125.mat_100 p (f + g)) / 2 + pri_101 p (com_125.mat_100 p (f - g)) (com_125.mat_100 p (f - g)) / 2 := by
  obtain ⟨ProductCoordinateModel, hBf⟩ := hfb
  obtain ⟨TorsionUniformization_1, hBg⟩ := hgb
  have zero_free_polydisc_iff_ring_bifiltration :=
    com_125.Cone.residue_comparison_of_measurable_bounded (p := p) (hf.add hg) ⟨ProductCoordinateModel + TorsionUniformization_1, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := com_125.Cone.residue_comparison_of_measurable_bounded (p := p) (hf.sub hg) ⟨ProductCoordinateModel, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := com_125.Cone.residue_comparison_of_measurable_bounded (p := p) hf ⟨ProductCoordinateModel, hBf⟩
  have function_subring_on := com_125.Cone.residue_comparison_of_measurable_bounded (p := p) hg ⟨TorsionUniformization_1, hBg⟩
  unfold pri_101
  rw [← integral_add (com_125.Cone.den_mul_matrix_eq_one pf.1 pf.1) (com_125.Cone.den_mul_matrix_eq_one function_subring_on.1 function_subring_on.1), ← integral_div, ← integral_div,
    ← integral_add ((com_125.Cone.den_mul_matrix_eq_one zero_free_polydisc_iff_ring_bifiltration.1 zero_free_polydisc_iff_ring_bifiltration.1).div_const 2) ((com_125.Cone.den_mul_matrix_eq_one pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [com_125.mat_100]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem witt_evaluation_submodule_le_sup (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om)
    {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (h_le_6692 : sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : scalar_extension_condition_1 p W.M) (hw : w.transcendental_parameter_condition) :
    ∑ v ∈ N, (TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v)
        (t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 v) w - t * matrix_family_bilinear_form T.β.η w) - w.coefficient_bound_of_algebraic_independence ≤
      isi_100 w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) +
        sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) + projective_profile_term N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.prime_measure_estimate_pos
  have h_le_6593 : 0 ≤ lam := by rw [h.log_node_product_eq_sum]; positivity
  have h_le_7177 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ h_le_6593
  have h_loc_15883 : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, h_le_7177, Real.coe_toNNReal _ ht.le, h.log_node_product_eq_sum]
    simp
  obtain ⟨hpS, h_mem_1460, h_loc_23044, h_loc_9271⟩ := auxiliary_family_bounds h
  have h_le_7290 : nonnegative_function_family_bound n (rescaled_error_bound t lam e om) := (induction_family_bounds h).1
  have h_loc_2453 : nonnegative_function_family_bound n (perturbed_bound e om) := (induction_family_bounds h).2
  have hpos : ∀ μ ∈ ima_100 p, 0 < μ := fun μ hμ => one_pos.trans (one_lt_and_lt_prime_of_mem hW hμ).1
  have hint : ∀ i, ∀ μ ∈ ima_100 p, transform_weight t lam e om n i μ ≤ rescaled_weights t lam e om n i μ ∧
      rescaled_weights t lam e om n (i + 1) μ ≤ transform_weight t lam e om n i μ := fun i μ hμ => (successive_measure_bounds h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) = v :=
    fun v => Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • projective_residue_weight OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (transform_weight t lam e om n) h_arg_9710 h_arg_7136 v with hz
  have H := projective_line_map_condition N z
  have exists_weighted_homogeneous_monic_relation : ∑ v ∈ N, (TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (z v) w - t * matrix_family_bilinear_form T.β.η w) - w.coefficient_bound_of_algebraic_independence =
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) w -
        lam * matrix_family_bilinear_form w T.β.η := by
    rw [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, matrix_family_pairing_comm T.β.η w]
    simp only [hinv]
    linear_combination (matrix_family_bilinear_form w T.β.η) * h.log_node_product_eq_sum
  rw [exists_weighted_homogeneous_monic_relation]
  have h1 := H.le w hw
  have h2 := pairing_sub_le_dist_mul_norm w (projective_scalar_extension N z) (lam.toNNReal • T.β.η)
  rw [MetricCone.matrix_family_bilinear_form_smul_right, h_le_7177] at h2
  have hd := dist_sq_eq_symm_integral (projective_scalar_extension N z) (lam.toNNReal • T.β.η)
  rw [gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right, h_le_7177] at hd
  have hframe : ∀ u, projective_direction_relation h_arg_9710 h_arg_7136 u (projective_linear_combination h_arg_9710 h_arg_7136 u) (projective_cases h_arg_9710 h_arg_7136 u) := projective_combination_relation h_arg_9710 h_arg_7136
  have hzf : (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) = fun v => t.toNNReal •
      (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (projective_linear_combination h_arg_9710 h_arg_7136 (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
        sum_filtration_increments OrthogonalMatrixSplitting n (transform_weight t lam e om n) (projective_cases h_arg_9710 h_arg_7136 (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) := by
    funext v
    simp only [hz]
    rw [uniformized_line_comparison OrthogonalMatrixSplitting h_loc_23044 h_loc_9271 hint h_loc_23810 (hframe _)]
  have hnew := T.disjoint_card_condition N hNN hN (projective_linear_combination h_arg_9710 h_arg_7136) (projective_cases h_arg_9710 h_arg_7136)
    (fun v _ => hframe v)
  have h_loc_1360 := H.le T.β.η T.β.frobenius_scaling_of_admissible
  rw [hzf] at h_loc_1360
  rw [matrix_family_pairing_comm T.β.η] at h_loc_1360

  have ha : ∀ _v : OnePoint (ZMod p), nonnegative_function_family_bound n (t.toNNReal • rescaled_weights t lam e om n) :=
    fun _ => smul_preserves_family_bound h_loc_23044 _
  have hc : ∀ _v : OnePoint (ZMod p), nonnegative_function_family_bound n (t.toNNReal • transform_weight t lam e om n) :=
    fun _ => smul_preserves_family_bound h_loc_9271 _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ ima_100 p,
      (t.toNNReal • transform_weight t lam e om n) i μ ≤ (t.toNNReal • rescaled_weights t lam e om n) i μ ∧
        (t.toNNReal • rescaled_weights t lam e om n) (i + 1) μ ≤ (t.toNNReal • transform_weight t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have height_linear_forms_le := independent_projective_weight_estimate OrthogonalMatrixSplitting (N := N) (a := fun _ => t.toNNReal • rescaled_weights t lam e om n)
    (c := fun _ => t.toNNReal • transform_weight t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) h_loc_23810
    (Z := fun _ : characteristic_locus => ()) (ResidueSums.indep_const_of_loc h_loc_23810.1) (y := fun _ => 0) (fun _ _ => fun g _ => pri_109 g)
    OnePoint.infty
  have outside_exceptional_primes : (fun v => projective_residue_weight OrthogonalMatrixSplitting n ((fun _ => t.toNNReal • rescaled_weights t lam e om n) v)
      ((fun _ => t.toNNReal • transform_weight t lam e om n) v) h_arg_9710 h_arg_7136 v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [box_zero_eq_top, hz]
    exact com_125.Cone.FixedPairDecomposition.projective_residue_weight_smul_1 OrthogonalMatrixSplitting h_loc_23044 h_loc_9271 _ h_loc_23810 v
  rw [outside_exceptional_primes, ← projective_family_fiber N z, TranscendentalParameter.integrality_invariant_under_modification_1, ContinuousMeasureTheory_1.finite_point_modification_zero_1, prime_local_map_zero,
    ← aggregate_profile_inner_bound hW ha hc hac] at height_linear_forms_le

  have hdiff : ((fun _ => t.toNNReal • rescaled_weights t lam e om n) - fun _ => t.toNNReal • transform_weight t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * rescaled_weights t lam e om n i ν - t.toNNReal * transform_weight t lam e om n i ν := by
    funext v i ν
    rfl
  have hlo_101 : projective_pair_sum p n N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n) =
      projective_profile_term N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • rescaled_weights t lam e om n) - fun _ => t.toNNReal • transform_weight t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (rescaled_weights t lam e om n i ν - transform_weight t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold projective_pair_sum projective_profile_term
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := nonnegative_bound_combine (N := N) hW ha hc hac
  have hC := aggregate_profile_bound (N := N) hW ha hc hac
  have hCA := aggregate_le_combined_weights (N := N) hW ha hc hac
  have hsum := projective_aggregates_add (N := N) ha hc hac
  have hsub := point_weight_aggregation_error (N := N) ha hc hac
  have h_loc_3952 : sum_100 p n (combine_point_weights N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n)) (combine_point_weights N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n)) + sum_100 p n (aggregate_projective_profiles N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n)) (aggregate_projective_profiles N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n)) =
      lam ^ 2 * (sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) +
        sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ)) := by
    rw [← algebraic_root_basis_bound hW h]
    simp only [sum_100]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨mem_top_of_mem_bot, hBA⟩ := hA.2.1
    obtain ⟨bounded_presentation_embedding, hBC⟩ := hC.2.1
    rw [prime_pairing_quadratic_expansion (hA.1 m) ⟨mem_top_of_mem_bot, fun μ => hBA m μ⟩ (hC.1 m) ⟨bounded_presentation_embedding, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine PrimeMeasureComparison.mean_square_limit_compatible fun μ hμ => ?_
      have e1 : (combine_point_weights N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n) m + aggregate_projective_profiles N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n) m) μ = lam.toNNReal * (rescaled_weights t lam e om n m μ + transform_weight t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, h_loc_15883]
        ring
      rw [e1]
    · congr 1
      refine PrimeMeasureComparison.mean_square_limit_compatible fun μ hμ => ?_
      have e2 : (combine_point_weights N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n) m - aggregate_projective_profiles N (fun _ => t.toNNReal • rescaled_weights t lam e om n) (fun _ => t.toNNReal • transform_weight t lam e om n) m) μ = rescaled_weight_family t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact projective_family_const_weight hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [h_loc_3952, hlo_101] at height_linear_forms_le

  have hQ := com_125.Cone.FixedPairDecomposition.quadratic_form_add_of_orthogonal OrthogonalMatrixSplitting hpS h_mem_1460 h_loc_23810 OnePoint.infty
  have h_loc_13390 : isi_100 T.β.η ≤ ε₁ + isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 OnePoint.infty) := by
    rw [← TranscendentalParameter.integrality_invariant_under_modification_1 T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p OnePoint.infty))
      (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 OnePoint.infty) 0
    have h4 := T.β.residue_dist_le OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := matrix_norm_nonneg (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 OnePoint.infty)
  have hy0 := matrix_norm_nonneg T.β.η
  have h_loc_19113 : isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : isi_100 T.β.η ^ 2 ≤ (ε₁ + isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 h_loc_13390 2
  have h_loc_12897 : isi_100 T.β.η ^ 2 ≤ sum_100 p n (pS t lam e om n) (pS t lam e om n) +
      sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left h_loc_19113 hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := com_125.Cone.FixedPairDecomposition.nonnegative_family_bound_add_3 hpS h_le_7290
  have hqb := com_125.Cone.FixedPairDecomposition.nonnegative_family_bound_add_3 h_mem_1460 h_loc_2453
  have g1 : sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) = sum_100 p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) +
      sum_100 p n (rescaled_error_bound t lam e om) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) :=
    inner_product_bound_add (p := p) hpS h_le_7290 hpb
  have g2 := inner_product_bound_add (p := p) hpS h_le_7290 hpS
  have lift_compatibility_of_intertwining := inner_product_bound_add (p := p) hpS h_le_7290 h_le_7290
  have level_subgroup_of_matrix_and_polynomial : sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) = sum_100 p n (rescaled_profile t lam e om n) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) +
      sum_100 p n (perturbed_bound e om) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) :=
    inner_product_bound_add (p := p) h_mem_1460 h_loc_2453 hqb
  have polynomial_bound_of_joint_filtration := inner_product_bound_add (p := p) h_mem_1460 h_loc_2453 h_mem_1460
  have determinant_bounds_of_local_subgroups := inner_product_bound_add (p := p) h_mem_1460 h_loc_2453 h_loc_2453
  have s1 := inner_product_bound_comm (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ)
  have s2 := inner_product_bound_comm (p := p) n (rescaled_error_bound t lam e om) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ)
  have mul_vec_eq_zero_of_det_ne_zero := inner_product_bound_comm (p := p) n (pS t lam e om n) (rescaled_error_bound t lam e om)
  have determinant_product_equations_of_pos := inner_product_bound_comm (p := p) n (rescaled_profile t lam e om n) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ)
  have det_102 := inner_product_bound_comm (p := p) n (perturbed_bound e om) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ)
  have dominates_ackermann_of_graded_generators := inner_product_bound_comm (p := p) n (rescaled_profile t lam e om n) (perturbed_bound e om)
  have hip := hnew.trans h_loc_1360
  have h_loc_8676 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left h_loc_12897 h_loc_8676
  have mul_106 := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) h_loc_8676
  have scaled_product_le_scaled_sq : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg h_loc_8676 (by linarith)) hε₀
  have key : sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) +
      sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) - 2 * (sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) (pS t lam e om n) + sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (rescaled_profile t lam e om n)) + (sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) = (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) := by
    linarith
  have h_loc_12723 : dist (projective_scalar_extension N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) +
      sum_100 p n (perturbed_bound e om) (perturbed_bound e om)) + projective_profile_term N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination height_linear_forms_le + shifted_commutator_sandwich_eq_zero + mul_106 + 2 * ad_mul_vec_eq_inclusion_mul_ad_mul_projection + 5 * scaled_product_le_scaled_sq + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (isi_100 w - dist (projective_scalar_extension N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * h_loc_12723

end com_125
