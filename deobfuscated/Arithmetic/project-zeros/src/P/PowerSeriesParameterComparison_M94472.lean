module
public import P.EvaluationConditionSmul_M42866
public import P.ResidueSpecializationSome_M15341
public import P.MatrixBoundsOfEntrywiseApprox_M81920
public import P.SkewPairingOfTendsto_M35023
public import P.NumField_Measure_M57014

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem GaloisDistribution_1.valuation_derivation_change_le (E : BlowupSequenceOpenCover L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos h_diff κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) int_109
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff k)
  rw [h1, h2]
  nlinarith

theorem power_series_parameter_comparison (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : galois_weight_type L) (w : Fin F.M → ℝ≥0), galois_weight_type.power_series_evaluation_condition E.g F.m a₀ → galois_weight_type.power_series_evaluation_condition E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₀ F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k)))
        (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨eq_zero_of_forall_lie_eq_zero, hT⟩ := GaloisDistribution_1.top (L := L)
  obtain ⟨cN, hN⟩ := GaloisDistribution_1.norm (L := L) κ
  obtain ⟨h_mem_1919, hO⟩ := GaloisDistribution_1.ske_100 hH κ (k + 1)
  obtain ⟨continuous_dbar_norm_sq_sum, hD⟩ := GaloisDistribution_1.mab_100 hH κ (k + (κ + 3) + 1)
  refine ⟨eq_zero_of_forall_lie_eq_zero + cN + h_mem_1919 + continuous_dbar_norm_sq_sum, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have h_loc_852 : ∀ c', c' ≤ eq_zero_of_forall_lie_eq_zero + cN + h_mem_1919 + continuous_dbar_norm_sq_sum → E.AffineRelationSystem c' := fun _ h => hE.mono h
  obtain ⟨W, h_le_4685, h_loc_15565, h_arg_7984⟩ := hT E (h_loc_852 eq_zero_of_forall_lie_eq_zero (by omega)) F
  have h1 := hO E (h_loc_852 h_mem_1919 (by omega)) F hM W h_le_4685 h_loc_15565 a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (h_loc_852 continuous_dbar_norm_sq_sum (by omega)) F hM W h_le_4685 h_arg_7984 w hw
  have h3 := hN E (h_loc_852 cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (MetricCone.pairing_sub_profile_bound
    (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₀ F.q F.X ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 a₁ F.q₁ (F.sequence_index_bound k)))
    (E.S.dist_le_of_rare_residue_error (F.ExtendedAuxiliaryPolynomialBounds w))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.number_field_measure_eq) _)
  have abv_100 := GaloisDistribution_1.valuation_derivation_change_le E k (κ + 3)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
