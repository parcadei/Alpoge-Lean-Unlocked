module

public import P.ExistsIterateCloseToConstant_M86898
public import P.FramePairingEqGammaDiv_M68858
public import P.BoundedParameterSetZero_M52142
public import P.ExistsAffinePairingLowerBound_M02665

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem initial_iterate_pairing (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • exists_iterate_close_to_constant F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := AdelicMeasure_7.frame_error_bound (L := L) hH
  obtain ⟨c₂, h₂⟩ := AdelicMeasure_7.exists_affine_pairing_lower_bound (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E h_loc_9427 F
  have hb := h₂ E h_loc_11752 F
  have hg := AdelicMeasure_7.frame_pairing_eq_gamma_div F
  obtain ⟨hcR, hZT, -⟩ := h_loc_13482
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have h_mem_2083 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ pol_110) h_mem_2083
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [BlowupSequenceOpenCover.A]
    exact Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_1198 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * galois_weight_pairing_2 F.m' (E.frame_vanishing_and_independence F.v) (F.e 0) := by
    rw [hg]; field_simp
  have h_le_5802 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZT
  have h_loc_6344 : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
    have h2 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      have h_mem_894 : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
      calc E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
            mul_le_mul_of_nonneg_right he h_mem_894.le
        _ = 1 := inv_mul_cancel₀ h_mem_894.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have hlo_102 : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_1098 : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) h_le_5802 _
    rw [inv_eq_one_div, le_div_iff₀ h_lt_1098]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := h_loc_6344
  have hlo_101 : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hlo_102 (by linarith)
  have hei_109 : galois_weight_pairing_2 F.m' (E.frame_vanishing_and_independence F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ matrix_family_bilinear_form F.B (exists_iterate_close_to_constant F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (galois_weight_pairing_2 F.m' (E.frame_vanishing_and_independence F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * matrix_family_bilinear_form F.B (exists_iterate_close_to_constant F 0) := mul_le_mul_of_nonneg_left hei_109 h_ne_zero_1198.le
  rw [hγ]
  nlinarith [hmul, hb, hlo_101]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily

end
