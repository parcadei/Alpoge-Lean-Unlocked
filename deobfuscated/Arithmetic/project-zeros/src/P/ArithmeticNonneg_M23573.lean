module

public import P.NumField_Measure_M79877
import P.ExistsAnnihilatorModPrincipal_M91504
import P.ScaledCoordinateMeasure_M95856
import P.BilinearFormLowerBound_M42036
import P.RealSliceIndexUnique_M15119

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction.NumberFieldMeasureBounds_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ParameterFamilyControl

open Classical

theorem slice_indicator_eq (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.preserves_product_and_polynomial then (E.real_slice j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < BlowupSequenceOpenCover.galois_polynomial_bounds τ j f τ' j' then (E.real_slice j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.real_slice j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [BlowupSequenceOpenCover.galois_polynomial_bounds, hτ]
    · simp [BlowupSequenceOpenCover.galois_polynomial_bounds, hj]
  simp only [BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.real_slice j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.preserves_product_and_polynomial <;> simp [hμ, hτ, hd, hj]

theorem arithmetic_nonneg (E : BlowupSequenceOpenCover L) : 0 ≤ E.arithmetic_measure_constant := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.inv_sq_pos.le

theorem normalized_root_weight_eq (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f) τ' d μ : ℝ) *
        E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.preserves_product_and_polynomial then E.arithmetic_measure_constant else 0 := by
  simp_rw [slice_indicator_eq]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.preserves_product_and_polynomial
  · simp only [if_pos h]
    have hlo : 0 < E.measure_scale_2 j := mul_pos E.g.beta_condition (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.real_slice j).indicator (1 : ℝ → ℝ) μ * (E.real_slice j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [ArithmeticDistributions.real_slice_index_unique_1 E j]
      by_cases hμ : μ ∈ Set.Ioc (E.measure_scale_2 j) (E.measure_scale_2 j * Real.exp E.arithmetic_measure_constant) <;> simp [hμ]
    rw [e, ArithmeticDistributions.integral_indicator_div_eq_log hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (arithmetic_nonneg E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem root_height_le_order_mul_scale (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    galois_weight_pairing_2 m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f)) (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := arithmetic_nonneg E
  unfold galois_weight_pairing_2 profile_comparison
  simp_rw [normalized_root_weight_eq]
  have h_loc_5629 : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.preserves_product_and_polynomial then E.arithmetic_measure_constant else 0) ≤
      if τ' = τ then E.arithmetic_measure_constant * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.preserves_product_and_polynomial <;> simp [hτ, hd, hj, hlen]
  have blo_104 : E.arithmetic_measure_constant ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.inv_sq_pos.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.preserves_product_and_polynomial then E.arithmetic_measure_constant else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.arithmetic_measure_constant * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => h_loc_5629 τ' d
    _ = E.arithmetic_measure_constant * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.arithmetic_measure_constant * f := mul_le_mul_of_nonneg_left (ArithmeticDistributions.sum_range_indicator_le m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left blo_104 (Nat.cast_nonneg _)

end ParameterFamilyControl

theorem exists_uniform_different_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f)) q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have hlo_110 : 4 ≤ E.nat_matrix_to_real := hE.1
  have nor_101 : 2 ≤ E.nat_matrix_to_real := by omega
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.galois_polynomial_bounds τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hF.2.2.2.1⟩
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) nor_101 global_bound_of_local_estimates global_bound_of_local_estimates hF.2.2.2.2 hX
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have polynomial_relation_iff : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hlo_110
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 polynomial_relation_iff.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ polynomial_relation_iff.ne',
            mul_one]
  have hg := ParameterFamilyControl.root_height_le_order_mul_scale E τ j f m
  linarith

end ExtendedRiemannHypothesis_1.GaloisPlaceAction.NumberFieldMeasureBounds_1

end
