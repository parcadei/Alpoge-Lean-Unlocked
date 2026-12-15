module
public import P.ThetaResidueMeasureData_M92251
public import P.BoundedProfileEstimate_M53961
public import P.MatrixSplittingShear_M71721
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.ModularEstimateOfDomination_M58996
public import P.NonnegativeFamilyBoundMono_M11071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D} {n : ℕ}
  {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset prime_measure_index}
  {G : Subgroup residue_coordinate_space} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_loc_230 ζ : ℝ}

theorem exists_fixed_frame_representative_1 :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
  show OnePoint.map (algebraMap (ZMod p) (padic_matrix_set_transform p)) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp only [OnePoint.map]
  exact congrArg Option.some (map_zero _)

omit [W.IsDense] in
theorem sum_filtration_increments_add (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) :
    projective_residue_weight OrthogonalMatrixSplitting n a c E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = sum_filtration_increments OrthogonalMatrixSplitting n a E₁ ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c E₂ := by
  have h : projective_linear_combination (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω
    show E₁ ω + (((0 : ZMod p).val : ℕ) : ZMod (p ^ n)) * E₂ ω = E₁ ω
    simp
  show sum_filtration_increments OrthogonalMatrixSplitting n a (projective_linear_combination E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) ⊞₂
    sum_filtration_increments OrthogonalMatrixSplitting n c (projective_cases E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) = _
  rw [h]
  rfl

theorem perturbed_increment_bound (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ) :
    isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ≤ 6 * M ^ 2 := by
  have hb := induction_family_bounds F.hyps
  have h1 := F.hSM
  have h2 := F.hn
  have h3 := F.hM
  refine bounded_profile_estimate OrthogonalMatrixSplitting F.hw F.hM F.hn F.hnp hb.1 hb.2 (fun i μ => ?_) (fun i μ => ?_) F.eventually_norm_sub_fderiv_le_second_variable
  · have := (scale_parameters_le F.hyps i μ).2.2.2.2.2.2.2.2.1
    show (com_125.function_adjusted_bound (real_weight_kernel t lam) e om i μ : ℝ) ≤ 4 * M
    linarith
  · have := (scale_parameters_le F.hyps i μ).2.2.2.2.2.2.2.2.2
    show (com_125.adjusted_scale_bound e om i μ : ℝ) ≤ 4 * M
    linarith

theorem perturbed_relation_bound_le (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ) :
    sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om) ≤ 36 * M ^ 4 := by
  have hb := induction_family_bounds F.hyps
  have h := Cone.FixedPairDecomposition.quadratic_form_add_of_orthogonal OrthogonalMatrixSplitting (a := rescaled_error_bound t lam e om) (c := perturbed_bound e om) hb.1 hb.2 F.eventually_norm_sub_fderiv_le_second_variable
    ((0 : ZMod p) : OnePoint (ZMod p))
  rw [sum_filtration_increments_add] at h
  have abv_100 := perturbed_increment_bound F
  have h0 := matrix_norm_nonneg (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136)
  rw [← h]
  calc isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_error_bound t lam e om) h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (perturbed_bound e om) h_arg_7136) ^ 2 ≤ (6 * M ^ 2) ^ 2 := by gcongr
    _ = 36 * M ^ 4 := by ring

theorem exists_bound_union (g : residue_coordinate_space) : (⟨g, I₀⟩ : FilteredNilpotentGenerators).exi_106 W = g • finite_coordinate_element W I₀ := rfl

theorem to_nnreal_half_add (he : 0 ≤ e) : (analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e).toNNReal = 1 / 2 + e.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by unfold analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing; positivity)]
  simp [analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing, Real.coe_toNNReal _ he]

theorem theta_residue_dist_le (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ)
    (θ : (Bool × Fin H') × G) (Z : W.M.F) (int_109 : dist (witt_lift_matrix_condition W (integer_residue_observable Y N' (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1))) Z ≤ η) :
    dist (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G θ)
      (t.toNNReal • ((theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ Z) ⊞₂ (1 / 2 + e.toNNReal) • ((θ.2 : residue_coordinate_space) • finite_coordinate_element W I₀))) ≤
      t * η := by
  have ht := F.ht
  unfold theta_level_weight
  rw [MetricCone.dist_smul_smul, Real.coe_toNNReal _ (by linarith)]
  have h1 := dist_translate_scaled_sum (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ witt_lift_matrix_condition W (integer_residue_observable Y N' (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1)))
    ((1 / 2 + e.toNNReal) • ((θ.2 : residue_coordinate_space) • finite_coordinate_element W I₀)) (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 ⊞₂ Z)
    ((1 / 2 + e.toNNReal) • ((θ.2 : residue_coordinate_space) • finite_coordinate_element W I₀))
  have h2 := dist_translate_scaled_sum (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136) (witt_lift_matrix_condition W (integer_residue_observable Y N' (coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1))) (theta_pair_observable OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136) Z
  rw [dist_self] at h1 h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem matrix_splitting_estimate (F : ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_loc_230 ζ)
    (θ : (Bool × Fin H') × G) :
    ∃ y : W.M.F, admissible_parameter y ∧ dist (theta_level_weight OrthogonalMatrixSplitting n om h_arg_9710 h_arg_7136 t e Y N' H' I₀ G θ)
      (t.toNNReal • (((sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n)
          (fun o => h_arg_9710 o + ((coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136) ⊞₂ y) ⊞₂
        (analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e).toNNReal • (⟨(θ.2 : residue_coordinate_space), I₀⟩ : FilteredNilpotentGenerators).exi_106 W)) ≤ t * η := by
  have hom : nonnegative_function_family_bound n om := by
    refine Cone.PrimeMeasures.nonnegative_family_bound_mono F.hyps.concatenate_intervals ?_
    have h1 := F.hyps.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.ramification_index_pos; positivity
    exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  rw [exists_bound_union, to_nnreal_half_add F.hyps.ramification_index_pos.le]
  have h_loc_24755 : (p : ℤ) - Y ≤ H' := by
    have h1 : (p : ℝ) - Y ≤ H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.measure_bound_1]
    exact_mod_cast h1
  have prime_measure_eq_2 : (Y : ℤ) ≤ p := by exact_mod_cast F.prime_measure_eq_2
  have hj := θ.1.2.isLt
  rcases hb : θ.1.1 with _ | _
  · have wed_100 : coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 = (θ.1.2 : ℤ) + 1 := by simp [coprime_plane_polynomial_conditions.prime_ideal_extension_step, hb]
    obtain ⟨PadicComplexRealization⟩ := F.edges ((θ.1.2 : ℤ) + 1) (abs_le.mpr ⟨by    omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc PadicComplexRealization.coefficient_family_condition_1 := PadicComplexRealization.siegel_uniformization_coordinates.1.1.comp Prod.snd
    refine ⟨witt_lift_matrix_condition W PadicComplexRealization.coefficient_family_condition_1, (bounded_parameter_set_of_loc hl).parameter_condition_of_local hl, ?_⟩
    rw [wed_100, ← (PadicComplexRealization.valuation_matrix_sum_formula OrthogonalMatrixSplitting F.hw hom F.eventually_norm_sub_fderiv_le_second_variable).1, matrix_splitting_shear OrthogonalMatrixSplitting F.eventually_norm_sub_fderiv_le_second_variable hom]
    exact theta_residue_dist_le F θ _ (by rw [wed_100]; exact PadicComplexRealization.mab_100)
  · have wed_100 : coprime_plane_polynomial_conditions.prime_ideal_extension_step Y H' θ.1 = (Y : ℤ) + θ.1.2 + 1 - p + p := by simp [coprime_plane_polynomial_conditions.prime_ideal_extension_step, hb]
    obtain ⟨PadicComplexRealization⟩ := F.edges ((Y : ℤ) + θ.1.2 + 1 - p) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩)
    have hl : Loc PadicComplexRealization.residue_fiber_coordinates := PadicComplexRealization.siegel_uniformization_coordinates.2.1.comp Prod.snd
    have height_bound_scaled_monomial := (PadicComplexRealization.valuation_matrix_sum_formula OrthogonalMatrixSplitting F.hw hom F.eventually_norm_sub_fderiv_le_second_variable).2
    have h_loc_19040 := PadicComplexRealization.valuation_aeval_lt_one_iff_specialize
    refine ⟨witt_lift_matrix_condition W PadicComplexRealization.residue_fiber_coordinates, (bounded_parameter_set_of_loc hl).parameter_condition_of_local hl, ?_⟩
    rw [wed_100, ← height_bound_scaled_monomial, matrix_splitting_shear OrthogonalMatrixSplitting F.eventually_norm_sub_fderiv_le_second_variable hom]
    exact theta_residue_dist_le F θ _ (by rw [wed_100]; exact h_loc_19040)

end com_125
