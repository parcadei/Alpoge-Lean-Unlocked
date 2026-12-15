module
public import P.FiniteResidueIndex_M37236
public import P.BoundedProfileEstimate_M53961
public import P.EqOfResidueAndDigit_M78104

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

namespace FiniteResidueIndex

variable {n : ℕ} {v : ℤ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} {I₀ : Finset prime_measure_index} {L L' : characteristic_locus → ℤ} {η : ℝ}

open PrimeCountingMeasure

omit [W.IsDense] in
private theorem uniform_independent_residue_digits_1 (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) :
    siegel_uniformization_1 (fun o => (((PadicComplexRealization.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((PadicComplexRealization.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (h_arg_7136 o, prime_power_digit p n (PadicComplexRealization.E₁ o), PadicComplexRealization.R o, PadicComplexRealization.R' o)) := by
  have hU : siegel_uniformization_1 (exi_114 PadicComplexRealization.E₁ fun o => (PadicComplexRealization.E₂ o, PadicComplexRealization.R o, PadicComplexRealization.R' o)) := PadicComplexRealization.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨number_field_polynomial_4, -, hind⟩ := uniform_pair_iff.1 hU
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o => (((PadicComplexRealization.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => prime_power_digit p n (PadicComplexRealization.E₁ o)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv number_field_polynomial_4 (prime_power_digit_equiv p n)
  obtain ⟨h_loc_14562, -, exists_log_height_bound_of_monic⟩ := uniform_pair_iff.1 h_loc_7251
  have hY : Indep (fun o => (PadicComplexRealization.E₂ o, PadicComplexRealization.R o, PadicComplexRealization.R' o))
      (exi_114 (fun o => (((PadicComplexRealization.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => prime_power_digit p n (PadicComplexRealization.E₁ o)) :=
    hind.symm.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => by simp [exi_114, h]
  have h3 := (Indep.indep_pair_reassoc hY exists_log_height_bound_of_monic).2
  refine ⟨h_loc_14562, h3.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => ?_⟩
  simp only [exi_114, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← PadicComplexRealization.cast_lift_eq ω, ← PadicComplexRealization.cast_lift_eq ω', h1]

private theorem filtration_increment_tuple_relation (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (c : ZMod (p ^ n)) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)) (sum_filtration_increments OrthogonalMatrixSplitting n a fun o => h_arg_9710 o + c * h_arg_7136 o) =
      paired_integrals_eq_diagonal p n a := by
  obtain ⟨h_loc_14562, hI⟩ := uniform_independent_residue_digits_1 PadicComplexRealization
  set Z := fun o => (h_arg_7136 o, prime_power_digit p n (PadicComplexRealization.E₁ o), PadicComplexRealization.R o, PadicComplexRealization.R' o) with int_109
  have h_loc_20222 := Indep.finite_polynomial_system_estimate h_loc_14562 hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((PadicComplexRealization.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => h_arg_9710 o + c * h_arg_7136 o := by
    funext ω
    simp only [Equiv.coe_addRight, int_109, PadicComplexRealization.residue_affine_eq ω]
    ring
  rw [hL] at h_loc_20222
  have hF : witt_lift_matrix_condition W (fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)) =
      witt_lift_matrix_condition W (exi_114 (fun o => h_arg_9710 o + c * h_arg_7136 o) Z) := by
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      simp only [exi_114, int_109, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : h_arg_9710 ω = h_arg_9710 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((PadicComplexRealization.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((PadicComplexRealization.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [PadicComplexRealization.residue_affine_eq, PadicComplexRealization.residue_affine_eq, e1, h2]
      simp only [eq_of_residue_and_digit e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : h_arg_9710 ω = h_arg_9710 ω' := by
        have a1 := PadicComplexRealization.residue_affine_eq ω
        have a2 := PadicComplexRealization.residue_affine_eq ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [exi_114, int_109, e1, h1, h2, h3, h4]
  rw [hF]
  exact filtration_pairing_eq_diagonal OrthogonalMatrixSplitting ha h_loc_20222.1 h_loc_20222.2

private theorem differential_tuple_comparison (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136))
    {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)) (sum_filtration_increments OrthogonalMatrixSplitting n a h_arg_7136) = paired_integrals_eq_diagonal p n a := by
  have hU : siegel_uniformization_1 (exi_114 PadicComplexRealization.E₁ (exi_114 PadicComplexRealization.E₂ fun o => (PadicComplexRealization.R o, PadicComplexRealization.R' o))) := PadicComplexRealization.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨-, hY, hind⟩ := uniform_pair_iff.1 hU
  obtain ⟨-, -, h2⟩ := uniform_pair_iff.1 hY
  have hI : Indep h_arg_7136 (exi_114 PadicComplexRealization.E₁ fun o => (PadicComplexRealization.R o, PadicComplexRealization.R' o)) :=
    (Indep.indep_pair_reassoc hind h2).2.mono (fun ω ω' h => by rw [← PadicComplexRealization.cast_lift_eq ω, ← PadicComplexRealization.cast_lift_eq ω', h])
      (FiniteMeasureModels.random_variable_relation_refl _)
  have hF : witt_lift_matrix_condition W (fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)) =
      witt_lift_matrix_condition W (exi_114 h_arg_7136 (exi_114 PadicComplexRealization.E₁ fun o => (PadicComplexRealization.R o, PadicComplexRealization.R' o))) := by
    apply valuation_matrix_eq_of_same_fibers
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [exi_114, h]
  rw [hF]
  exact filtration_pairing_eq_diagonal OrthogonalMatrixSplitting ha (uniform_pair_iff.1 h_loc_23810).2.1 hI

theorem weighted_product_prime_estimate (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) :
    (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂
        sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) h_arg_7136) ⊞₂ witt_lift_matrix_condition W PadicComplexRealization.coefficient_family_condition_1 = PadicComplexRealization.int_100 OrthogonalMatrixSplitting t lam e om ∧
      (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) (fun o => h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂
        sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) h_arg_7136) ⊞₂ witt_lift_matrix_condition W PadicComplexRealization.residue_fiber_coordinates = PadicComplexRealization.weighted_prime_element OrthogonalMatrixSplitting t lam e om := by
  obtain ⟨-, -, h_mem_621, haS⟩ := coordinate_family_bounds h
  have hpos : ∀ μ ∈ ima_100 p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.measure_eq_of_bound
    have h2 : 0 < 1 / (2 * e) := by
      have := h.ramification_index_pos
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have harnack_imaginary_part : ∀ i ≤ n, ∀ μ ∈ ima_100 p, 1 ≤ subring_mem_of_generators t lam e om n i μ := fun i hi μ hμ => by
    have hc := (scaled_coefficients_eq h (hpos μ hμ) i).2.2.2 hi
    have hy := cubic_splitting_height_rescale h (hpos μ hμ)
    have hq := (analytic_differentiability_condition_24.splitting_index_bounds hy i).1
    have hω := hy.weight_nonneg_4 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [analytic_differentiability_condition_24.a']
    linarith
  have han : ∀ μ ∈ ima_100 p, subring_mem_of_generators t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (scaled_coefficients_eq h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := cubic_splitting_height_rescale h (hpos μ hμ)
    have hT := (analytic_differentiability_condition_24.antitone_and_eventually_zero hy).2 n (Nat.sub_le n 1)
    have hk : analytic_differentiability_condition_24.exists_integral_lift_of_integer e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n = 0 := by
      unfold analytic_differentiability_condition_24.exists_integral_lift_of_integer
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.ratio_pos_1.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [analytic_differentiability_condition_24.a', analytic_differentiability_condition_24.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.period_product_eq_zero_of_commute n hi₀]
    norm_num
  have h_loc_13516 : siegel_uniformization_1 (exi_114 PadicComplexRealization.E₁ (exi_114 PadicComplexRealization.E₂ fun o => (PadicComplexRealization.R o, PadicComplexRealization.R' o))) := PadicComplexRealization.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨number_field_polynomial_4, hY, -⟩ := uniform_pair_iff.1 h_loc_13516
  obtain ⟨double_block_equiv_1, -, -⟩ := uniform_pair_iff.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := sheared_pair_trace_relation PadicComplexRealization.siegel_uniformization_coordinates.1 (v : ZMod (p ^ n))
    exact bounded_profile_pair_estimate OrthogonalMatrixSplitting hW haS h_mem_621 harnack_imaginary_part han number_field_polynomial_4 double_block_equiv_1 PadicComplexRealization.residue_affine_eq PadicComplexRealization.cast_lift_eq hU
  · have hU := sheared_pair_trace_relation PadicComplexRealization.siegel_uniformization_coordinates.2 ((v + p : ℤ) : ZMod (p ^ n))
    have h_loc_20222 := siegel_uniformization_1.finite_polynomial_system_estimate h_loc_13516 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : siegel_uniformization_1 fun o => PadicComplexRealization.E₁ o + (p : ZMod (p ^ (n + 1))) * PadicComplexRealization.E₂ o := by
      have := (uniform_pair_iff.1 h_loc_20222).1
      simpa only [exi_114, Equiv.coe_addRight] using this
    have hr : ∀ o, (((PadicComplexRealization.E₁ o + (p : ZMod (p ^ (n + 1))) * PadicComplexRealization.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_arg_9710 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_arg_7136 o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, PadicComplexRealization.residue_affine_eq, PadicComplexRealization.cast_lift_eq]
      push_cast
      ring
    exact bounded_profile_pair_estimate OrthogonalMatrixSplitting hW haS h_mem_621 harnack_imaginary_part han hF double_block_equiv_1 hr PadicComplexRealization.cast_lift_eq hU


theorem uniform_pair_estimate (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) (hW : pri_102) {t lam e RootCorootAxioms : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : PositiveScaleParameters t lam e RootCorootAxioms k i₀ n om) (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : RootCorootAxioms ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) - 6 * η * M ^ 2 ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 I₀)) (projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s') := by
  obtain ⟨hpS, h_mem_1460, -, -⟩ := auxiliary_family_bounds h
  set X := fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o) with hX
  set y := projective_residue_weight OrthogonalMatrixSplitting n (pS t lam e om n) (rescaled_profile t lam e om n) h_arg_9710 h_arg_7136 s' with hy
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (witt_lift_matrix_condition W X) (sum_filtration_increments OrthogonalMatrixSplitting n (pS t lam e om n) (projective_linear_combination h_arg_9710 h_arg_7136 s'))
    (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_profile t lam e om n) (projective_cases h_arg_9710 h_arg_7136 s'))
  have hA : matrix_family_bilinear_form (witt_lift_matrix_condition W X) (sum_filtration_increments OrthogonalMatrixSplitting n (pS t lam e om n) (projective_linear_combination h_arg_9710 h_arg_7136 s')) = paired_integrals_eq_diagonal p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact differential_tuple_comparison OrthogonalMatrixSplitting PadicComplexRealization h_loc_23810 hpS
    · exact filtration_increment_tuple_relation OrthogonalMatrixSplitting PadicComplexRealization hpS _
  have hB : matrix_family_bilinear_form (witt_lift_matrix_condition W X) (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_profile t lam e om n) (projective_cases h_arg_9710 h_arg_7136 s')) = paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) := by
    rcases s' with _ | s
    · have e0 : h_arg_9710 = fun o => h_arg_9710 o + (0 : ZMod (p ^ n)) * h_arg_7136 o := by
        funext o
        simp
      show matrix_family_bilinear_form (witt_lift_matrix_condition W X) (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_profile t lam e om n) h_arg_9710) = _
      have h0 := filtration_increment_tuple_relation OrthogonalMatrixSplitting PadicComplexRealization h_mem_1460 0
      rw [← e0] at h0
      exact h0
    · exact differential_tuple_comparison OrthogonalMatrixSplitting PadicComplexRealization h_loc_23810 h_mem_1460
  have h_loc_4533 : paired_integrals_eq_diagonal p n (pS t lam e om n) + paired_integrals_eq_diagonal p n (rescaled_profile t lam e om n) ≤ matrix_family_bilinear_form (witt_lift_matrix_condition W X) y := by
    rw [← hA, ← hB]
    exact height_bound_scaled_monomial
  have h_loc_15306 : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (rescaled_profile t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := scale_parameters_le h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : isi_100 y ≤ 6 * M ^ 2 :=
    bounded_profile_estimate OrthogonalMatrixSplitting hW hM hn hnp hpS h_mem_1460 (fun i μ => (h_loc_15306 i μ).1) (fun i μ => (h_loc_15306 i μ).2)
      (uniformization_projective_transform (p := p) h_loc_23810 s').1
  have hd : dist (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (fin_110 I₀)) ≤ η := by
    rw [dist_comm]
    exact PadicComplexRealization.projection_dist_le
  have hab := pairing_sub_profile_bound y (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (fin_110 I₀))
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at hab
  have height_bound_prod : isi_100 y * dist (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (fin_110 I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [height_bound_prod, this, h_loc_4533]

theorem projection_test_approximation (PadicComplexRealization : FiniteResidueIndex W n v h_arg_9710 h_arg_7136 I₀ L L' η) :
    isi_100 (witt_lift_matrix_condition W PadicComplexRealization.coefficient_family_condition_1) ≤ isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + η ∧ isi_100 (witt_lift_matrix_condition W PadicComplexRealization.residue_fiber_coordinates) ≤ isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + η := by
  set X : characteristic_locus → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × PadicComplexRealization.ρ × PadicComplexRealization.ρ := fun o => (PadicComplexRealization.E₁ o, h_arg_7136 o, PadicComplexRealization.R o, PadicComplexRealization.R' o)
    with h_loc_21112
  have hX : Loc X := by
    refine Loc.smooth_curve_pair_function PadicComplexRealization.eventually_norm_sub_fderiv_le_second_variable.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h_loc_21112, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← PadicComplexRealization.cast_lift_eq ω, ← PadicComplexRealization.cast_lift_eq ω', h2]
  have hp2 : ∀ ω ω', h_arg_7136 ω = h_arg_7136 ω' →
      (p : ZMod (p ^ (n + 1))) * PadicComplexRealization.E₂ ω = (p : ZMod (p ^ (n + 1))) * PadicComplexRealization.E₂ ω' := by
    intro ω ω' h
    rw [← PadicComplexRealization.cast_lift_eq ω, ← PadicComplexRealization.cast_lift_eq ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (PadicComplexRealization.E₂ ω), ← ZMod.natCast_zmod_val (PadicComplexRealization.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : characteristic_locus → Δ), observable_relation Z X → isi_100 (witt_lift_matrix_condition W Z) ≤ isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + η := by
    intro Δ Z int_109
    have h_loc_18142 : Loc Z := Loc.smooth_curve_pair_function hX int_109
    have h1 : isi_100 (witt_lift_matrix_condition W Z) ≤ isi_100 (witt_lift_matrix_condition W X) := by
      have hsq : isi_100 (witt_lift_matrix_condition W Z) ^ 2 ≤ isi_100 (witt_lift_matrix_condition W X) ^ 2 := by
        rw [local_value_sq_eq h_loc_18142, local_value_sq_eq hX]
        exact entropy_le_of_observable hX int_109
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : isi_100 (witt_lift_matrix_condition W X) ≤ isi_100 (witt_lift_matrix_condition W (fin_110 I₀)) + η := by
      have ht := dist_triangle (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (fin_110 I₀)) 0
      have hn : dist (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W (fin_110 I₀)) ≤ η := by
        rw [dist_comm]
        exact PadicComplexRealization.projection_dist_le
      unfold isi_100
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [h_loc_21112, Prod.mk.injEq] at h
    simp only [FiniteResidueIndex.coefficient_family_condition_1, h.1, h.2.2.1]
  · simp only [h_loc_21112, Prod.mk.injEq] at h
    simp only [FiniteResidueIndex.residue_fiber_coordinates, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end FiniteResidueIndex

theorem characteristic_locus_translate {n : ℕ} (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (v : ℤ) :
    projective_direction_relation h_arg_9710 h_arg_7136 ((v : ZMod p) : OnePoint (ZMod p)) (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) h_arg_7136 := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  · funext ω
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, projective_linear_combination]
    simp only [admissible_ray_of_local_bounds, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem matrix_splitting_shear {n : ℕ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)} (h_loc_23810 : siegel_uniformization_1 (exi_114 h_arg_9710 h_arg_7136)) {om : ℕ → ℝ → ℝ≥0}
    (hom : nonnegative_function_family_bound n om) (v : ℤ) :
    sum_filtration_increments OrthogonalMatrixSplitting n om (fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o) ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136 =
      sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_9710 ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n om h_arg_7136 := by
  have hs := filtration_sum_of_shift_le OrthogonalMatrixSplitting hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) h_loc_23810
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * h_arg_9710 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * h_arg_7136 ω) =
      fun o => h_arg_9710 o + (v : ZMod (p ^ n)) * h_arg_7136 o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end com_125
