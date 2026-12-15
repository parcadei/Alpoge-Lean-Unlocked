module
public import P.SquareCornerBounds_M08298
import P.ExistsRatOfHeightBound_M64312
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.WeightedExceptionBound_M46911
import P.DistResidueMapLe_M30227
import P.PairingSingletonEqIntegral_M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

structure FiniteMeasureScaleBounds (S S₁ δ : ℝ) : Prop where
  power_lower_bound : 10 ^ 9 ≤ S₁
  log_identity : S₁ ^ 8 ≤ S
  inv_scale_le : 1 / (4 * S₁) ≤ δ
  inv_le_one_1 : δ ≤ 1
  exists_bounded_degree_coefficients : ∃ ω : indexed_polynomial_family_parameter_condition, S ^ 140 ≤ ω.Λ

namespace FiniteMeasureScaleBounds

variable {S S₁ δ : ℝ}

theorem succ_pow_five_le_majorant (hr : FiniteMeasureScaleBounds S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.power_lower_bound]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.log_identity

theorem exists_same_power_classes_generated (hr : FiniteMeasureScaleBounds S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.power_lower_bound
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.succ_pow_five_le_majorant
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  refine ⟨h1, hS, by linarith, prime_bound_le, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.inv_scale_le
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.inv_scale_le
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem derivation_bound_of_gauss_valuation (hr : FiniteMeasureScaleBounds S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h_loc_9582 := hr.log_identity
  have hp : 0 < S₁ ^ 8 := by positivity
  have exh_100 : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have abv_100 : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left exh_100 abv_100
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end FiniteMeasureScaleBounds

theorem scale_comparison {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.WeightedFiberEstimate x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : characteristic_locus → Θ} (int_109 : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (h_le_3447 : η ≤ 1) :
    w.WeightedFiberEstimate (x ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  obtain ⟨h1, h_le_2782, hS, prime_bound_le, hinv, level_ne_one, h_le_6691⟩ := hr.exists_same_power_classes_generated
  have hS₁ := hr.power_lower_bound
  have h5 := hr.succ_pow_five_le_majorant
  have hδ1 := hr.inv_le_one_1
  obtain ⟨s, hs, module_condition_of_valuation_and_aut, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates int_109 hσ prime_bound_le hδ1 hH
  have h_lt_505 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_6374 : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ prime_bound_le]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prime_bound_le)).trans (by linarith)
  have h_le_1556 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  set RationalSymplecticTransport := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_515 : 0 ≤ RationalSymplecticTransport := by positivity
  have h_le_8732 : RationalSymplecticTransport ≤ 100 * S₁ ^ 3 := by
    have : RationalSymplecticTransport ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_le_7914 : ρ * RationalSymplecticTransport ≤ 100 * S₁ ^ 4 := by
    calc ρ * RationalSymplecticTransport ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ h_le_8732 h_lt_515 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have h_loc_19218 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have integral_polynomial_data_1 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_loc_20888 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS hη h_le_3447 (by linarith) (by linarith) (by linarith)
    (by linarith) h_loc_20888 hr' (IsRat.smul w.exists_bihomogeneous_coordinates hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * RationalSymplecticTransport = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h_lt_325 : 0 ≤ Real.log S := by linarith
    have h_le_3817 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_loc_19667 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * RationalSymplecticTransport + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_loc_19667 level_ne_one (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * RationalSymplecticTransport + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) h_lt_325
    nlinarith
  · show dist u (x ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ o + ρ * δ + η
    have e1 := MetricCone.dist_translate_scaled_sum r (ρ • s) x (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
    rw [MetricCone.dist_smul_smul] at e1
    have e2 := mul_le_mul_of_nonneg_left module_condition_of_valuation_and_aut h_lt_505
    have spe_100 := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
    nlinarith

theorem local_weighted_fiber_estimate_1 {S S₁ δ : ℝ} (hr : FiniteMeasureScaleBounds S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.WeightedFiberEstimate x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (h_le_3447 : η ≤ 1) :
    w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  obtain ⟨h1, h_le_2782, hS, -, -, level_ne_one, -⟩ := hr.exists_same_power_classes_generated
  have hlt_103 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_le_6695 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_le_2782) hη
  have hS₁ := hr.power_lower_bound
  have h5 := hr.succ_pow_five_le_majorant
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ hlt_103]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have lie_103 : 0 < N := Nat.succ_pos _
  have h_loc_24857 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_le_6503 : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h_le_3817 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have h_le_825 : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_6354 : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_7064 : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := rational_box_estimate w.exists_bihomogeneous_coordinates ω hS hinv h_le_3447 (by linarith) hD int_109 hr' lie_103 h_le_7064
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_loc_24857
  have h_le_4414 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast lie_103)
  have h_loc_6511 : a * η = 2 * S₁ := by rw [ha]; field_simp
  have h_loc_10773 : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ h_le_4414]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have h_lt_325 : 0 ≤ Real.log S := by linarith
    have h_loc_19003 : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul h_le_6503 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_loc_19003.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) h_lt_325
    nlinarith
  · have e1 := SiegelGeneratorStep.dist_filtration_map_le_2 Z r x
    have e2 := dist_triangle u (filtration_level_condition_bounded_filtration_map Z r) (filtration_level_condition_bounded_filtration_map Z x)
    linarith

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteResidueWeights_1
