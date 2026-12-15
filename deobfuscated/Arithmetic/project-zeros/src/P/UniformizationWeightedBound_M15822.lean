module

public import P.Finset_NNReal_M86188

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.MetricWeights

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis ExtendedRiemannHypothesis_1.Sub_100
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

theorem admissible_field_set_add {p q : Mri_100 𝔏} (hp : admissible_field_set p) (hq : admissible_field_set q) : admissible_field_set (p ⊞₂ q) := by
  have h1 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (1 : ℝ) : Mri_100 𝔏) p q
  have h2 := MetricCone.pairing_box_add_of_opposite (Mri_100.const (-1 : ℝ) : Mri_100 𝔏) p q
  simp only [Mri_100.bilinear_form_const_left] at h1 h2
  unfold admissible_field_set at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem uniformization_weighted_bound (x y : Mri_100 𝔏) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h1 : dist (x ⊞₂ y) x = isi_100 y := by
    rw [dist_comm]
    exact MetricCone.dist_add_right_1 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + isi_100 y
  linarith

theorem weighted_lower_bound_lipschitz_1 (S : MetricApproximationData 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization) {y y' x : Mri_100 𝔏} (hy : admissible_field_set y)
    (hy' : admissible_field_set y') (hx : admissible_field_set x) :
    |S.local_exponent_sum_sub_correction Λ y (S.R Λ x) - S.local_exponent_sum_sub_correction Λ y' (S.R Λ x)| ≤ dist y y' * isi_100 x := by
  have hm := S.maps_into_target Λ hΛ x hx
  have h := S.abs_sub_le_mul_dist _ hm _ (S.parametrization_subset hΛ) y y' hy hy'
  rw [S.dist_transform_eq Λ hΛ x hx] at h
  have e : S.local_exponent_sum_sub_correction Λ y (S.R Λ x) - S.local_exponent_sum_sub_correction Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold MetricApproximationData.local_exponent_sum_sub_correction
    ring
  rw [e]
  exact h

theorem abs_pairing_sub_le_norm_mul_dist (S : MetricApproximationData 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization) {y x x' : Mri_100 𝔏} (hy : admissible_field_set y)
    (hx : admissible_field_set x) (hx' : admissible_field_set x') :
    |S.local_exponent_sum_sub_correction Λ y (S.R Λ x) - S.local_exponent_sum_sub_correction Λ y (S.R Λ x')| ≤ isi_100 y * dist x x' := by
  have hm := S.maps_into_target Λ hΛ x hx
  have hm' := S.maps_into_target Λ hΛ x' hx'
  have h := S.abs_sub_le_mul_dist _ hm _ hm' y 0 hy Mri_100.projection_eq_zero_of_galois
  rw [S.eq_zero_of_derivation_relation _ hm, S.eq_zero_of_derivation_relation _ hm', sub_zero, sub_zero] at h
  have hd := S.nonexpansive_on Λ hΛ x x' hx hx'
  have e : S.local_exponent_sum_sub_correction Λ y (S.R Λ x) - S.local_exponent_sum_sub_correction Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold MetricApproximationData.local_exponent_sum_sub_correction
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem metric_approximation_of_filtration_bound (S : MetricApproximationData 𝔏 X) {SmallRangeSequence : Set (Mri_100 𝔏)} {Y : Finset (Mri_100 𝔏)}
    {P : Finset (Mri_100 𝔏 × Mri_100 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.AnalyticParametrization)
    (hst : S.UniformTestBounds SmallRangeSequence Y P e ε Λ) (hL : filtration_pair_bound Y P r) (valuation_test_element : filtration_range_condition Y r' κ SmallRangeSequence) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : Mri_100 𝔏} (h_loc_504 : A • u₀ ∈ Y) (h_mem_1062 : admissible_field_set u₀) (hu₁ : admissible_field_set u₁)
    (hz₁ : admissible_field_set z₁) (hw₁ : admissible_field_set w₁) (hz₂ : z₂ ∈ SmallRangeSequence) (hw₂ : admissible_field_set w₂) (h_arg_128 : A • w₂ ∈ SmallRangeSequence)
    (hdu : dist u₁ u₀ ≤ θ) (h_lt_573 : dist z₁ z₂ ≤ θ) (h_loc_24226 : dist w₁ w₂ ≤ θ) (h_loc_6260 : isi_100 u₀ ≤ ρ)
    (hnz : isi_100 z₁ ≤ ρ) (h_loc_16518 : isi_100 w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.local_exponent_sum_sub_correction Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.local_exponent_sum_sub_correction Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (MetricCone.matrix_norm_nonneg _).trans h_loc_6260
  have hA : (0 : ℝ) ≤ A := A.2
  have h_loc_21826 : admissible_field_set z₂ := (valuation_test_element z₂ hz₂).1
  have ha₁ : admissible_field_set (A • (u₁ ⊞₂ w₁)) := MetricApproximationData.admissible_field_set_smul (admissible_field_set_add hu₁ hw₁) A
  have hb₁ : admissible_field_set (A • (u₀ ⊞₂ w₂)) := MetricApproximationData.admissible_field_set_smul (admissible_field_set_add h_mem_1062 hw₂) A
  have hc₁ : admissible_field_set (A • w₁) := MetricApproximationData.admissible_field_set_smul hw₁ A
  have hc₂ : admissible_field_set (A • w₂) := MetricApproximationData.admissible_field_set_smul hw₂ A
  have h_le_5113 : isi_100 u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at h_loc_6260
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have h_le_7504 : isi_100 z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_lt_573
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have h_le_3626 : isi_100 (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [MetricCone.gauss_valuation_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [uniformization_weighted_bound u₁ w₁]) hA
  have h_le_8367 : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left ((MetricCone.dist_translate_scaled_sum _ _ _ _).trans (by linarith)) hA
  have hnc : isi_100 (A • w₁) ≤ A * ρ := by
    rw [MetricCone.gauss_valuation_smul]
    exact mul_le_mul_of_nonneg_left h_loc_16518 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h_loc_24226 hA
  have constraint_indicator_product : dist z₁ z₂ * isi_100 (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul h_lt_573 h_le_3626 (MetricCone.matrix_norm_nonneg _) hθ
  have joint_observable_filtration : isi_100 z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul h_le_7504 h_le_8367 dist_nonneg (by linarith)
  have binary_cubic_value_1 : dist z₁ z₂ * isi_100 (A • w₁) ≤ θ * (A * ρ) := mul_le_mul h_lt_573 hnc (MetricCone.matrix_norm_nonneg _) hθ
  have dedekind_weierstrass_of_integrality : isi_100 z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul h_le_7504 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have decode_assignment := weighted_lower_bound_lipschitz_1 S hΛ hz₁ h_loc_21826 ha₁
  have E2 := abs_pairing_sub_le_norm_mul_dist S hΛ h_loc_21826 ha₁ hb₁
  have indexed_polynomial_row := weighted_lower_bound_lipschitz_1 S hΛ hz₁ h_loc_21826 hc₁
  have finitary_prime_condition := abs_pairing_sub_le_norm_mul_dist S hΛ h_loc_21826 hc₁ hc₂
  have h_loc_14014 := MetricApproximationData.UniformTestBounds.drop S hΛ hst hL valuation_test_element h_loc_504 h_mem_1062 hz₂ hw₂ h_arg_128 he hκ
  rw [abs_le] at decode_assignment E2 indexed_polynomial_row finitary_prime_condition h_loc_14014 ⊢
  constructor <;> linarith [decode_assignment.1, decode_assignment.2, E2.1, E2.2, indexed_polynomial_row.1, indexed_polynomial_row.2, finitary_prime_condition.1, finitary_prime_condition.2, h_loc_14014.1, h_loc_14014.2]

end ExtendedRiemannHypothesis_1.Sub_100.MetricWeights
