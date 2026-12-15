module
public import P.ThetaResidueMeasureData_M92251
public import P.ExistsUniformIntegerObservable_M14601
public import P.HypersurfaceStabilizerCondition_M77118
public import P.ObservableRelationPrimePowerZeroOne_M54326
public import P.IntegerResidueLogBound_M96857

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem locus_weight_projection (Y N' : ℕ) (i : Fin 2) : observable_relation (locus_weight_pair Y N' i) (fin_110 (prime_index_window Y N')) := by
  intro a b hab
  have h0 : a (sum_sq_norm_inner_matrix_mul_vec_eq Y 0) = b (sum_sq_norm_inner_matrix_mul_vec_eq Y 0) := congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq Y 0, by simp [prime_index_window]⟩
  have h1 : a (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) = b (sum_sq_norm_inner_matrix_mul_vec_eq N' 1) := congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 1, by simp [prime_index_window]⟩
  have h2 : a (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) = b (sum_sq_norm_inner_matrix_mul_vec_eq N' 2) := congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq N' 2, by simp [prime_index_window]⟩
  fin_cases i <;> simp [locus_weight_pair, integer_observable, integer_coordinate_1, exists_uniform_adjoint_residual_bound, PrimeLocalAnalysis.exists_geometric_bound_of_generators, h0, h1, h2]

theorem prime_power_range_bound (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D) (hw : pri_102) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : PositiveScaleParameters t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (prime_measure_eq_2 : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (h_loc_6042 : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (exh_100 : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (measure_consistency : 0 < LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (h_loc_24755 : LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S ≤ Y)
    (measure_bound_1 : (p : ℝ) - Y ≤ ζ * LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (hζ : ζ ≤ 1) (prime_measure_eq_1 : 0 ≤ ζ)
    (prime_measure_eq : 4 * LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S + k ≤ p) (prime_measure_eq_4 : 3 ≤ k) (prime_condition_of_integral_matrix : k * t ≤ p)
    (hτ : LogarithmicScaleBounds_1.hypersurface_stabilizer_condition p n N' ≤ 1 / 8) (h_le_3157 : LogarithmicScaleBounds_1.matrix_subspace_measure S p n Y N' ≤ 1) (parameter_pos_1 : LogarithmicScaleBounds_1.exists_intertwining_equiv S p n N' ≤ δ ^ 2 / 4)
    (prime_measure_bound_7 : δ ^ 2 / 4 + 2 * LogarithmicScaleBounds_1.logarithmic_error S p n Y N' + LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (prime_bound_le : 0 < δ) :
    ∃ h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n), prime_power_residue_condition_1 (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition p n N') ![h_arg_9710, h_arg_7136] (locus_weight_pair Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I)],
        Nonempty (ThetaResidueMeasureData_1 OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 t lam e S k i₀ om (prime_index_window Y N') (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I)
          Y N' (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) (LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k) (1 / k) δ S (LogarithmicScaleBounds_1.logarithmic_error S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := derivation_residue_error_estimate (m := p ^ n) hY hN hm h_loc_6042
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = LogarithmicScaleBounds_1.hypersurface_stabilizer_condition p n N' := by simp [LogarithmicScaleBounds_1.hypersurface_stabilizer_condition]
  rw [e₀] at h₁ h₂
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_le_6644 : 0 ≤ LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k := by unfold LogarithmicScaleBounds_1.sqrt_scaled_product_le_one; positivity
  have exists_uniform_witt_lifts : prime_power_residue_condition_1 (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition p n N') ![E₁, E₂] (locus_weight_pair Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → characteristic_locus → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact PrimeBilinearForms.uniform_pair_vector hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, exists_uniform_witt_lifts, ?_⟩
  have h_linIndep_45 : ∀ i, DependsOn (locus_weight_pair Y N' i) ((prime_index_window Y N' : Finset prime_measure_index) : Set prime_measure_index) := fun i =>
    FiniteMeasureModels.depends_on_of_observable (FiniteMeasureModels.finite_coordinate_projection_depends_on _) (locus_weight_projection Y N' i)
  have h_loc_1054 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_loc_16186 := prime_power_residue_error_bound OrthogonalMatrixSplitting h_linIndep_45 exists_uniform_witt_lifts hτ h_loc_1054
  have hHN : theta_measure_condition OrthogonalMatrixSplitting n (prime_index_window Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_loc_16186 a c ha hc ha' hc' v).mono parameter_pos_1
  obtain ⟨h_le_4595, four_mul_sq_le_size, -⟩ := integer_residue_log_bound W hY hN
  have h_le_5388 : isi_100 (witt_lift_matrix_condition W (fin_110 (prime_index_window Y N'))) + 1 ≤ S := by linarith
  have local_measure_eq : ∀ v : ℤ, isi_100 (witt_lift_matrix_condition W (integer_residue_observable Y N' v)) ≤ S := fun v => by
    have := four_mul_sq_le_size v
    linarith
  have h_le_7150 : 0 ≤ LogarithmicScaleBounds_1.matrix_subspace_measure S p n Y N' := by unfold LogarithmicScaleBounds_1.matrix_subspace_measure LogarithmicScaleBounds_1.hypersurface_stabilizer_condition; positivity
  have edges : ∀ v : ℤ, |v| ≤ LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S → |v + p - Y| ≤ 2 * LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S →
      Nonempty (FiniteResidueIndex W n v E₁ E₂ (prime_index_window Y N') (integer_residue_observable Y N' v) (integer_residue_observable Y N' (v + p))
        (LogarithmicScaleBounds_1.logarithmic_error S p n Y N')) := by
    intro v wed_100 hv'
    obtain ⟨L⟩ := residue_window_exception_bound (H' := LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) hY hN prime_measure_eq_2 wed_100 hv' hQ hU hi h₁ h₂
    exact ResiduePairLift.prime_window_residue_comparison hY hN prime_measure_eq_2 wed_100 hv' h_loc_24755 hQ hU h_le_7150 h_le_3157 L W
  have h_le_1264 : (projective_residue_set p (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) k).card = k := by
    classical
    unfold projective_residue_set
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact coprime_plane_polynomial_conditions.card_balanced_indices (by omega)
  have h_le_3772 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := uniform_projective_subset_estimate OrthogonalMatrixSplitting hw h hU (N' := projective_residue_set p (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) k) (by omega) h_le_3772 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((projective_residue_set p (LogarithmicScaleBounds_1.filtration_data_of_injective_cast Y S) k).card : ℝ)⁻¹ + 1 / k) = LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k := by
    rw [h_le_1264]
    simp [LogarithmicScaleBounds_1.sqrt_scaled_product_le_one, one_div]
  rw [eT] at T
  have prime_measure_eq_3 : 1 / (k : ℝ) ≤ LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 matrix_comparison_of_local_data.le
    simp only [LogarithmicScaleBounds_1.sqrt_scaled_product_le_one, one_div]
    nlinarith
  have exi_115 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroup_average (Lift.finite_coordinate_stabilizer (fin_110 (prime_index_window Y N')) I)
        (filtration_level_condition_bounded_filtration_map (fin_110 (prime_index_window Y N')) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n) (rescale_weight_family t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W (prime_index_window Y N')))
        (filtration_level_condition_bounded_filtration_map (fin_110 (prime_index_window Y N')) (filtration_level_condition_bounded_filtration_map (fin_110 (prime_index_window Y N')) (projective_residue_weight OrthogonalMatrixSplitting n (scaled_weight_family t lam e om n)
          (rescale_weight_family t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finite_coordinate_element W (prime_index_window Y N'))) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_filtration_dist_le_1 (FiniteMeasureModels.loc_finite_coordinate_projection _) _ (by positivity)
  filter_upwards [exi_115] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      eventually_norm_sub_fderiv_le_second_variable := hU
      T := T
      prime_measure_eq_3 := prime_measure_eq_3
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      measure_upper_bound := h_le_5388
      local_measure_eq := local_measure_eq
      ht := ht
      hH := hHN
      edges := edges
      prime_measure_eq_2 := prime_measure_eq_2
      measure_bound_1 := measure_bound_1
      hζ := hζ
      prime_measure_eq := prime_measure_eq
      prime_measure_eq_4 := prime_measure_eq_4
      prime_condition_of_integral_matrix := prime_condition_of_integral_matrix
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold LogarithmicScaleBounds_1.logarithmic_error; positivity
      parameter_pos_1 := by positivity
      prime_measure_bound_7 := prime_measure_bound_7
      hδ1 := hδ1
      prime_bound_le := prime_bound_le.le
      parameter_le := h_le_3772.le
      prime_measure_eq_1 := prime_measure_eq_1
      measure_consistency := measure_consistency }

end com_125
