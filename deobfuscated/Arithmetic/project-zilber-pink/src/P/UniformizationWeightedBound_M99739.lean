module
public import P.ScalarExtensionEstimates_M95462
public import P.ResidueWeightDistBound_M76756
public import P.BoundedProfileEstimate_M53961
public import P.SuccessiveMeasureBounds_M36440
public import P.ModularEstimateOfDomination_M58996
public import P.UniformizationOfBasisImages_M73033
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.FamilyBoundAdd_M30296
public import P.EventuallyNormSubFderivLeSecondVariabl_M32731
public import P.PosOfMemParameterSet_M95172
public import P.FinsetSumCharacterCongr_M81169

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

theorem frobenius_scaling_algebraic_relation (x y : W.M.F) :
    TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (x ⊞₂ y) = TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) x ⊞₂ TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) y := by
  have hiso : Isometry (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) : W.M.F → scalar_extension_condition_1 p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := dist_sq_eq_symm_integral (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) a) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) b)
    have h2 := dist_sq_eq_symm_integral a b
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, TranscendentalParameter.bilinear_form_eq_of_frame, TranscendentalParameter.bilinear_form_eq_of_frame, TranscendentalParameter.bilinear_form_eq_of_frame] at h1
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact map_cone_add_of_dist_eq hiso.lipschitz (fun a z => TranscendentalParameter.filtration_transform_smul z a) (hiso.dist_eq x y)

theorem uniformization_weighted_bound (x y : W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y 0 0
  rw [box_zero_eq_top] at h
  exact h

theorem quadratic_perturbation_estimate {R P ε₁ η θ δ M : ℝ} (h_le_389 : R ^ 2 = P) (hlo_118 : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (h_le_4691 : η + ε₁ ≤ 1) (h_ne_zero_1249 : 0 ≤ θ) (h_le_5931 : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have first_period_eq : 0 ≤ M := by linarith
  have congruent_one_pow : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have h_loc_10984 : M ≤ M ^ 2 := by nlinarith
  have shifted_commutator_sandwich_eq_zero : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have mul_106 : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have norm_continuity_condition : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ h_ne_zero_1249
  have matrix_norm_estimate_1 : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right h_le_5931 hε0
  have connected_invariant_open_comparison : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right h_le_5931 (mul_nonneg hη (sq_nonneg M))
  have card_orthogonal_set_le : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right h_le_5931 (mul_nonneg first_period_eq hε0)
  have differential_generating_system_seven : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right h_loc_10984 hε0
  have differential_generating_system_2 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have differential_generating_system : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have differential_generating_system_1 : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem scaled_quadratic_difference_le {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have add_le_mul_add_div := mul_le_mul_of_nonneg_left h3 ht
  have mul_pow_add_sq_le := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem neg_paired_integrals_bound {n : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : ScalarExtensionEstimates OrthogonalMatrixSplitting n E₁ E₂ A C ε δ) (I₀ : Finset prime_measure_index) (g : residue_coordinate_space) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    -paired_integrals_eq_diagonal p n A - paired_integrals_eq_diagonal p n C - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (g • finite_coordinate_element W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := exists_projection_action_decomposition (W := W) (I₀ := I₀) (g := g) int_109
  rw [hg, frobenius_scaling_algebraic_relation, matrix_family_pairing_comm]
  have h1 := pairing_box_add_of_opposite β.η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) u) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (B.exi_106 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [matrix_family_pairing_comm] at h2 h3
  linarith

theorem residue_pair_splitting_estimate (hw : pri_102) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e S k i₀ n om) {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : ResiduePairEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (h_le_4691 : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation h_arg_9710 h_arg_7136 s L L')
    {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 (exi_114 (exi_114 h_arg_9710 h_arg_7136) Z))
    {I₀ : Finset prime_measure_index} {G : Subgroup residue_coordinate_space} [Fintype G] (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) (w : scalar_extension_condition_1 p W.M)
    (hz : measure_threshold_condition I₀ η ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z))
    (measure_upper_bound : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) ≤ M) (h_loc_17884 : isi_100 (witt_lift_matrix_condition W Z) ≤ M)
    (h_le_5388 : ∀ s' : OnePoint (ZMod p), paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) - 6 * η * M ^ 2 ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 I₀)) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    subgroup_residue_weight I₀ G s t.toNNReal w θ ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ≤
      subgroup_residue_weight I₀ G s t.toNNReal w θ
          ((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) -
        t * matrix_family_bilinear_form T.β.η w + t * isi_100 w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, h_loc_8499, h_loc_2342⟩ := uniform_pair_iff.1 int_109
  have h_le_2234 : siegel_uniformization_1 (exi_114 L L') := PrimeMoments.projective_direction_relation.eventually_norm_sub_fderiv_le_second_variable hF hE
  obtain ⟨hL₁, hL₂, h_le_3634⟩ := uniform_pair_iff.1 h_le_2234
  have exc_101 : 0 ≤ t := by linarith
  have h_loc_4764 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t exc_101
  have first_period_eq : 0 ≤ M := by linarith
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.residue_dist_le s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.measure_eq_of_bound
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.ramification_index_pos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : nonnegative_function_family_bound n om :=
    ⟨h.concatenate_intervals.1, h.concatenate_intervals.2.1, h.concatenate_intervals.2.2.1, fun m hm => h.concatenate_intervals.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, h_le_4539, haN⟩ := theta_matrix_family_bounds h
  have h_mem_621 := (coordinate_family_bounds h).2.2.1
  obtain ⟨hpS, h_mem_1460, -, -⟩ := auxiliary_family_bounds h
  have hqp : ∀ m, ∀ μ ∈ ima_100 p, rescaled_profile t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ rescaled_profile t lam e om n m μ := fun m μ hμ =>
    (successive_measure_bounds h m (PrimeLevelMeasure.pos_of_mem_parameter_set hμ)).1
  have hca : ∀ m, ∀ μ ∈ ima_100 p, om m μ ≤ extend_witt_coordinate_lift om n m μ := fun m μ _ => by
    unfold extend_witt_coordinate_lift
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have h_loc_15306 : ∀ i μ, (extend_witt_coordinate_lift om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (theta_conjugation_inverse_matrix t lam e om n i μ : ℝ) ≤ 4 * M ∧ (coordinate_subspace t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := scale_parameters_le h i μ
    have ho := h.valuation_bound_of_four_term_relation i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold extend_witt_coordinate_lift
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold theta_conjugation_inverse_matrix
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ≤ 6 * M ^ 2 :=
    bounded_profile_estimate OrthogonalMatrixSplitting hw hM hn hnp h_le_4539 hom (fun i μ => (h_loc_15306 i μ).1) (fun i μ => (h_loc_15306 i μ).2.1) h_le_2234
  have h_le_1447 : isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ≤ 6 * M ^ 2 :=
    bounded_profile_estimate OrthogonalMatrixSplitting hw hM hn hnp haN h_mem_621 (fun i μ => (h_loc_15306 i μ).2.2.1) (fun i μ => (h_loc_15306 i μ).2.2.2) h_le_2234
  have h_loc_20959 : ∀ {a : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n a → bou_100 L (sum_filtration_increments OrthogonalMatrixSplitting n a L) := fun ha =>
    ((OrthogonalMatrixSplitting.cone_additive_and_bounded hL₁).2 _ (cone_of_nonnegative_family OrthogonalMatrixSplitting ha)).2
  have h_loc_3357 : ∀ {a : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n a → bou_100 L' (sum_filtration_increments OrthogonalMatrixSplitting n a L') := fun ha =>
    ((OrthogonalMatrixSplitting.cone_additive_and_bounded hL₂).2 _ (cone_of_nonnegative_family OrthogonalMatrixSplitting ha)).2
  have hsum : mem_polar_cone_1 (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L) := by
    rw [← add_head_shift OrthogonalMatrixSplitting h_le_4539 haN hL₁]
    exact (equivariant_sum_filtration_increments OrthogonalMatrixSplitting (PrimeIntegrals_2.family_bound_add_1 h_le_4539 haN)).preserved_under_nonneg_shift _ hL₁
  obtain ⟨hd, -, -⟩ := polar_cone_of_indep h_le_3634 ((equivariant_sum_filtration_increments OrthogonalMatrixSplitting h_le_4539).preserved_under_nonneg_shift _ hL₁) ((equivariant_sum_filtration_increments OrthogonalMatrixSplitting haN).preserved_under_nonneg_shift _ hL₁) hsum
    (h_loc_20959 h_le_4539) (h_loc_20959 haN) (h_loc_3357 hom) (h_loc_3357 h_mem_621)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, nonnegative_function_family_bound n a → nonnegative_function_family_bound n b → subspace_comparison p n a b = subspace_comparison p n b a := fun ha hb => by
    rw [← dist_sq_filtration_sums OrthogonalMatrixSplitting ha hb hL₁, ← dist_sq_filtration_sums OrthogonalMatrixSplitting hb ha hL₁, dist_comm]
  obtain ⟨h_mem_2089, hp2, rat_norm_inv_two_le_one⟩ := PrimeIntegrals_1.difference_eq_sum_self_pairings (p := p) hw h
  have hD : dist (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ^ 2 = (sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) := by
    rw [hd, dist_sq_filtration_sums OrthogonalMatrixSplitting h_le_4539 haN hL₁, dist_sq_filtration_sums OrthogonalMatrixSplitting hom h_mem_621 hL₂, hp2, rat_norm_inv_two_le_one, hdc h_mem_621 hom, hdc haN h_le_4539]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases wed_100 : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [wed_100]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => wed_100 h.symm⟩
  have log_height_rat_cast_le_1 : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s ≠ exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s' := fun h =>
    hs' ((exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective h).symm
  have hX2 : isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ^ 2 = (sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) := by
    rw [← pairing_self_eq_norm_sq, modular_estimate_of_domination OrthogonalMatrixSplitting hpS hpS h_mem_1460 h_mem_1460 (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ≤ 12 * M ^ 2 := by
    have h1 : dist (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ≤ isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') + isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') := by
      have h0 := dist_triangle (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') 0 (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') = dist (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') :=
      (pow_left_inj₀ (matrix_norm_nonneg _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have h_loc_16121 : mem_polar_cone_1 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ∧ bou_100 (exi_114 h_arg_9710 h_arg_7136) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') := FixedPairDecomposition.residue_weight_mem OrthogonalMatrixSplitting hpS h_mem_1460 hE s'
  have hYX : matrix_family_bilinear_form (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') = prime_weighted_sum p t lam e om n (extend_witt_coordinate_lift om n) om := by
    rw [interlaced_filtration_bound OrthogonalMatrixSplitting h_le_4539 hom hpS h_mem_1460 hca hqp hE hF hs']
    unfold prime_weighted_sum
    have e2 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (extend_witt_coordinate_lift om n m ⊓ om m))
        (com_125.mat_100 p (pS t lam e om n m - rescaled_profile t lam e om n m)) =
        ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (om i)) (com_125.mat_100 p (rescaled_error_profile t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : extend_witt_coordinate_lift om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, extend_witt_coordinate_lift, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have h_loc_24996 : observable_relation L (exi_114 h_arg_9710 h_arg_7136) ∧ observable_relation L' (exi_114 h_arg_9710 h_arg_7136) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have h_loc_8052 : bou_100 (exi_114 h_arg_9710 h_arg_7136) (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') :=
    (box_cone_and_is_closed_of_bounded_parameters (exi_114 h_arg_9710 h_arg_7136)).1.box _ (bou_100.mono (h_loc_20959 h_le_4539) h_loc_24996.1) _ (bou_100.mono (h_loc_3357 hom) h_loc_24996.2)
  have h_loc_16807 : matrix_family_bilinear_form ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') = matrix_family_bilinear_form (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') := by
    have h0 := (polar_cone_of_indep h_loc_2342.symm (mem_polar_cone_of_local h_loc_8499.1) PrimeAverages.zero_mem_polar_cone
      (by rw [box_zero_eq_top]; exact mem_polar_cone_of_local h_loc_8499.1) (bounded_parameter_set_of_loc h_loc_8499.1) ((box_cone_and_is_closed_of_bounded_parameters Z).1.zero) h_loc_8052 h_loc_16121.2).2.1
    rw [bilinear_form_zero_right, zero_add, zero_box_add_1] at h0
    rw [binary_sum_comm (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (witt_lift_matrix_condition W Z), h0]
  have height_linear_forms_le : ∀ g : G, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) T.β.η - T.β.η.coefficient_bound_of_algebraic_independence ≤ t * (prime_weighted_sum p t lam e om n (extend_witt_coordinate_lift om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁)) := by
    intro g
    have h2 := marked_fiber_dichotomy_of_val_le_two p log_height_rat_cast_le_1 (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) 0 T.β.frobenius_scaling_of_admissible
    rw [TranscendentalParameter.estimate_zero, box_zero_eq_top, add_zero] at h2
    have h3 := TranscendentalParameter.bilinear_form_le_specialization T.β.η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)))) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')
    rw [TranscendentalParameter.recover_lattice_coordinate, matrix_family_pairing_comm (T.β.η.exi_113 _), bilinear_form_smul_left, h_loc_4764] at h3
    have h4 := reindex_projection_error_bound (hG g g.2) hz θ (y := (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')))
    have hfX : dist (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ≤ ε₁ := T.β.residue_dist_le s'
    have h5 := (abs_le.1 (pairing_sub_profile_bound ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s'))).2
    have abv_100 := (abs_le.1 (pairing_sub_profile_bound (witt_lift_matrix_condition W (fin_110 I₀)) (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s'))).1
    have hnz : isi_100 ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ≤ 6 * M ^ 2 + M := (uniformization_weighted_bound _ _).trans (by linarith)
    have exists_bounded_lattice_generators_1 : isi_100 (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) ≤ dist (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') := dist_triangle _ _ _
    have e1 : isi_100 ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) * dist (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) * dist (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') ≤ M * ε₁ := mul_le_mul measure_upper_bound hfX dist_nonneg first_period_eq
    have spe_100 := h_le_5388 s'
    rw [h_loc_16807, hYX] at h5
    have finite_prime_condition_of_max_valuation_diff : matrix_family_bilinear_form (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) ≤ (prime_weighted_sum p t lam e om n (extend_witt_coordinate_lift om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 I₀)) (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) by linarith) h_ne_zero_1249
      have dot_product_singleton_words := mul_le_mul_of_nonneg_left (show isi_100 (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) ≤ isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have ad_cube_apply_eq_ad_apply := mul_le_mul_of_nonneg_left finite_prime_condition_of_max_valuation_diff exc_101
    linarith
  have hei_109 : ∀ g : G, t * (prime_weighted_sum p t lam e om n (theta_conjugation_inverse_matrix t lam e om n) (coordinate_subspace t lam e om n) - ε₁) + t * θ * (-paired_integrals_eq_diagonal p n (pS t lam e om n) - paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) - δ) ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) T.β.η - T.β.η.coefficient_bound_of_algebraic_independence := by
    intro g
    have hr := T.difference_eq_sum_self_pairings s hs L L' hF
    simp only [TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_singleton] at hr
    rw [smul_metric_cone_box, smul_metric_cone_box]
    have c1 := TranscendentalParameter.estimate_add_limit_le_translate T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ t.toNNReal • witt_lift_matrix_condition W Z)
      (t.toNNReal • (θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)))
    have c2 := TranscendentalParameter.estimate_add_limit_le_translate T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L')) (t.toNNReal • witt_lift_matrix_condition W Z)
    have h_loc_22801 : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (t.toNNReal • witt_lift_matrix_condition W Z)) T.β.η := by
      rw [TranscendentalParameter.filtration_transform_smul, bilinear_form_smul_left]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (bou_100.parameter_condition_of_local (bounded_parameter_set_of_loc h_loc_8499.1) h_loc_8499.1))
    have hng : matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (t.toNNReal • (θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)))) T.β.η =
        t * θ * matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) T.β.η := by
      rw [TranscendentalParameter.filtration_transform_smul, TranscendentalParameter.filtration_transform_smul, bilinear_form_smul_left, bilinear_form_smul_left, h_loc_4764]
      ring
    have hn := neg_paired_integrals_bound OrthogonalMatrixSplitting T.β I₀ (g : residue_coordinate_space) h_loc_8499.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg exc_101 h_ne_zero_1249)
    linarith
  have definable_exists_finite_coefficient_data := quadratic_perturbation_estimate hX2 (matrix_norm_nonneg _) hR hε0 hη h_le_4691 h_ne_zero_1249 h_le_5931 hδ hM
  have hgb : ∀ g : G, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) w ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) w +
        (-(t * matrix_family_bilinear_form T.β.η w) + t * isi_100 w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := height_linear_forms_le g
    have hl := hei_109 g
    have twisted_real_part_cosine_bound := TranscendentalParameter.single_depth_weight_difference_ge (t.toNNReal • T.β.η) w (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)))
      (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)))
    rw [TranscendentalParameter.single_depth_weight_smul, TranscendentalParameter.single_depth_weight_smul, bilinear_form_smul_left, gauss_valuation_smul, MetricCone.dist_smul_smul, h_loc_4764] at twisted_real_part_cosine_bound
    have h_diff_20 : dist (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) ≤ dist (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') := by
      have a1 := dist_translate_scaled_sum ((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) (θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) ((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) (θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))
      have a2 := dist_translate_scaled_sum (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') (witt_lift_matrix_condition W Z) (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') (witt_lift_matrix_condition W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : isi_100 T.β.η ≤ isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁ := by
      have evr_100 := TranscendentalParameter.bilinear_form_le_specialization T.β.η T.β.η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')
      rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at evr_100
      have blm_100 : isi_100 T.β.η ≤ isi_100 (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) := (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 evr_100
      have def_100 : isi_100 (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) ≤ dist (T.β.η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s')) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') := dist_triangle _ _ _
      linarith [T.β.residue_dist_le s']
    have bracket_quadratic_form_le : dist (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀)) ^ 2 ≤ (sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg h_diff_20 2
    have definable_formula_exists_arrays : isi_100 T.β.η ^ 2 ≤ (isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁) ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) hnb 2
    have exists_log_height_bound_of_monic : t * (prime_weighted_sum p t lam e om n (theta_conjugation_inverse_matrix t lam e om n) (coordinate_subspace t lam e om n) - prime_weighted_sum p t lam e om n (extend_witt_coordinate_lift om n) om) = t * (sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) := by rw [h_mem_2089]
    have eva_104 : t * ((sum_100 p n (pS t lam e om n) (pS t lam e om n) + sum_100 p n (rescaled_profile t lam e om n) (rescaled_profile t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (isi_100 (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') + ε₁))) ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) T.β.η -
        TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := scaled_quadratic_difference_le exc_101 bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq exc_101])
    have det_eq_weight_two_minor := mul_le_mul_of_nonneg_right hs1 (matrix_norm_nonneg w)
    linarith
  unfold subgroup_residue_weight
  calc (𝔼 g : G, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) w)
      ≤ 𝔼 g : G, (TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L') ⊞₂ witt_lift_matrix_condition W Z) ⊞₂ θ • ((g : residue_coordinate_space) • finite_coordinate_element W I₀))) w +
          (-(t * matrix_family_bilinear_form T.β.η w) + t * isi_100 w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end com_125
