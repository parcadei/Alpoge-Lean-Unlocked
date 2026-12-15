module

public import P.WeightSequenceData_M83083
public import P.ExistsUniformApproximationExponent_M06729
public import P.NumField_Measure_M71071
public import P.RankCorrectionBound_M38449
public import P.DifferenceEqSumSelfPairings_M68304
public import P.CorrectedBlockApply_M39989

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinguished_pairing_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.weight_sequence_field_element) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  intro k
  obtain ⟨shifted_commutator_sandwich_eq_zero, c1, h1⟩ := GaloisMeasures_1.exists_uniform_approximation_exponent hH (k + 2)
  obtain ⟨mul_106, c2, h2⟩ := GaloisMeasures_1.add hH (k + 2)
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := GaloisMeasures_1.difference_eq_sum_self_pairings hH (k + 2)
  refine ⟨max shifted_commutator_sandwich_eq_zero (max mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection), max c1 (max c2 curve_point_vanishing_of_fiber_hypotheses), ?_⟩
  intro E hE F hF
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_loc_209 : ∀ {m r : ℕ} {a : galois_weight_type L} {δ δ' : ℝ}, δ ≤ δ' → E.galois_weight_bound_1 m r δ a → E.galois_weight_bound_1 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
    exact (h q q' X X' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions).trans hδ
  have matrix_bound_of_spectral_control : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, h_mem_990⟩ := Local_1.ResidueConfigurations_1.ResidueCoordinates_1.siegel_uniformization_of_coloring F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_loc_209 (matrix_bound_of_spectral_control (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf h_mem_990
  have spe_100 := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_loc_209 (matrix_bound_of_spectral_control (le_max_of_le_right (le_max_right _ _))) hF)
  rw [GaloisMeasures_1.rank_correction_bound F C hC hCf h_mem_990] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.beta_condition
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h_loc_21736 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
