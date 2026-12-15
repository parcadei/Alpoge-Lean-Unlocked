module

public import P.IntervalIndexUnique_M43692
public import P.BilinearFormLowerBound_M42036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open NumberFieldMeasures_1

theorem antitone_weight_support_estimate : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → SmallRangeSequence E.w E.sc m q → siegel_uniformization_1 X →
      isi_100 (E.A • E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) ^ 2 ≤
        E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm h_loc_17113 hmn hσ h_loc_12459 hr hq hX
  have h_le_6533 : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) :=
    frame_power_series_condition_1 E (fun τ j k => galois_weight_le_one E r (fun _ _ k => h_loc_12459 k) τ j k)
      (fun τ j k => prime_data_succ_le E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => prime_data_eq_zero_of_le E _ (le_trans hrm hk) τ j)
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hon⟩
  have hcR : k + 5 ≤ E.nat_matrix_to_real := hE.1
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) (by omega) global_bound_of_local_estimates global_bound_of_local_estimates hq hX
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < E.sc.T := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_lt_305 : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega : k + 5 ≠ 0)) hE.2.1
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos h_loc_18580 _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos h_loc_18580 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos h_lt_305 _) (pow_le_pow_left₀ h_lt_305.le hZT _)
  have hy2 : isi_100 (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) ^ 2 ≤
      galois_weight_pairing_2 m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have h_loc_3952 := galois_weight_configuration_sum E (fun _ => σ) hrm (fun _ j => h_le_6533 j) (fun _ j => h_loc_12459 j)
  rw [Finset.sum_const, nsmul_eq_mul] at h_loc_3952
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold BlowupSequenceOpenCover.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.beta_condition.le h_lt_305.le)
  have h_lt_1098 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos h_lt_305 2).ne', one_mul]
  rw [MetricCone.gauss_valuation_smul, mul_pow]
  calc (E.A : ℝ) ^ 2 * isi_100 (E.ℛ.pow_100 (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (galois_weight_pairing_2 m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.arithmetic_measure_constant * (E.configuration_weight_sum.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, h_loc_3952, ← h_lt_1098, hA]
        ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
