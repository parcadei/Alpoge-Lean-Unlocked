module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.NonzeroPolynomialEntryBound_M75265
public import P.CoordinateActionEstimate_M48500
public import P.BoundedPairingCoordinateEstimate_M48409
public import P.BilinearFormLowerBound_M42036
public import P.UniformizationOfEncodingBounds_M69489

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasureBounds
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coordinate_extension_uniform_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.PolynomialListSizeBounds f n m F Λ → f a τ i ≠ 0 →
      SmallRangeSequence E.w E.sc m q → E.arithmetic_parameter_condition_1 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → siegel_uniformization_1 X →
      E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F
            (E.galois_index_step (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f a τ i))) q X)
          (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := NumberFieldIntegration_8.coordinate_action_estimate hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 h_loc_1951 hX => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, h_le_6571, hne_107, h_ne_zero_1014, h_loc_4252, -⟩ := NumberFieldIntegration_8.nonzero_polynomial_entry_bound E hI period_pairing_add_left_1 h_loc_5708
  have h_loc_14658 : ∀ {b : galois_weight_type L}, E.EncodingSizeBounds m b q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.nat_matrix_to_real := h_loc_13482.1
  have h_ne_zero_1079 : 1 ≤ E.nat_matrix_to_real := by omega
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : 2 * k + 9 ≠ 0)).trans h_loc_13482.2.1
  have pol_110 : (1 : ℝ) ≤ E.sc.T := map_zeta_ratio.trans hZT
  have adj_101 : 0 < E.sc.T := by linarith
  have h_le_8797 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have h1 : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have h_loc_22088 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ h_diff.le hZT _
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
      _ ≤ E.g.β := h_loc_22088
  have hw := (E.ℛ.preserved_under_nonneg_shift X (h_loc_14658 h_loc_4252) h_loc_5708 hX).mul_volume_ball_le_lintegral_of_circle_average
  have hu := (E.ℛ.preserved_under_nonneg_shift X (h_loc_14658 h_le_6571) h_loc_5708 hX).mul_volume_ball_le_lintegral_of_circle_average
  have wed_100 := (E.ℛ.preserved_under_nonneg_shift X (h_loc_14658 hne_107) h_loc_5708 hX).mul_volume_ball_le_lintegral_of_circle_average
  have hu' := (E.ℛ.preserved_under_nonneg_shift X (h_loc_14658 h_ne_zero_1014) h_loc_5708 hX).mul_volume_ball_le_lintegral_of_circle_average
  have h_loc_6445 : ∀ {b : galois_weight_type L}, E.EncodingSizeBounds m b q → isi_100 (E.ℛ.pow_100 b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E h_loc_11752 m q b X hb hX
    have h0 := MetricCone.matrix_norm_nonneg (E.ℛ.pow_100 b q X)
    nlinarith
  have h_loc_10644 := h₁ E h_loc_9427 f n m F Λ q X a τ i hI period_pairing_add_left_1 h_loc_5708 h_loc_23479 hX
  have huv := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ h_ne_zero_1079 (h_loc_14658 h_le_6571) (h_loc_14658 hne_107) h_loc_5708 h_loc_5708 hX hX
  have hwv := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ h_ne_zero_1079 (h_loc_14658 h_loc_4252) (h_loc_14658 hne_107) h_loc_5708 h_loc_5708 hX hX
  have hdist : dist (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.weighted_prime_data (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) (E.galois_index_step (τ, i))) F
      (E.galois_index_step (τ, i)))) q X ⊞₂ E.ℛ.pow_100 (E.frame_vanishing_and_independence (NumberFieldIntegration_8.prime_sum_parameters E (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F
        (E.galois_index_step (τ, i)))) q X) (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := h_loc_14658 h_ne_zero_1014
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.coordinate_extension_uniformization_2 E.ℛ h_ne_zero_1079 (h_loc_14658 h_le_6571) (h_loc_14658 hne_107) hA' h_loc_5708 hX
  exact NumberFieldIntegration_8.bounded_pairing_coordinate_estimate E k hw hu wed_100 hu' (h_loc_6445 h_loc_4252) (h_loc_6445 hne_107) h_loc_10644 huv hwv hdist h_le_8797 hβ

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasureBounds

end
