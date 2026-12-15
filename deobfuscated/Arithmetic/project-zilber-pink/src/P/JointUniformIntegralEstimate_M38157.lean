module
public import P.GaloisJointUniformEstimate_M84098
public import P.ExistsUniformWeightPowerBound_M89921
public import P.CardCoordinateExtension_M32419
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.UniformBoundOfGeneratedAlgebra_M14995
public import P.ExistsRatOfHeightBound_M88502
public import P.ProfileComparisonNonneg_M16642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L}

private theorem normalized_error_le_quarter {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (torsion_points_modular_matrix_property : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_loc_21736 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ torsion_points_modular_matrix_property
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_loc_21736 h_le_3902.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have h_loc_102 : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem configuration_error_bound {d c G configuration_set e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (h_loc_16502 : c ≤ r) (hne_106 : 0 ≤ G) (h_mem_2016 : G ≤ r) (h_arg_14662 : G ≤ r ^ 2)
    (h_le_5045 : 0 ≤ configuration_set) (h_loc_22674 : configuration_set ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_loc_10641 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_le_5905 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul h_loc_16502 (by linarith) (by linarith) hr0.le
  have h_le_7435 : c * (G + configuration_set + 1) ≤ r * (3 * r ^ 2) := mul_le_mul h_loc_16502 (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul h_le_7435 h_loc_10641 h_le_5905 (by positivity)
    have e1 : 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2) = 10 * (c * (G + configuration_set + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have complex_derivative_eq : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have spe_100 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul h_loc_16502 hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have finite_prime_condition_of_max_valuation_diff : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have h_le_3848 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) h_le_5905
  have matrix_submodule_bound_combined : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have h_ne_zero_861 : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have integral_polynomial_hypothesis_of_aux_conditions : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + configuration_set + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr h_ne_zero_861
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem FlatUltrafilterModel.invariant_profile_coordinate_comparison {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q b)
    (hc : w.extension_set_of_finset ≤ sc.T) (MatrixParameterBounds : w.InvariantPairApproximation sc β exponents a) {Z X : characteristic_locus → mem_of_coordinate_extension w.D q} {U₀ : characteristic_locus → mem_of_coordinate_extension w.D exponents}
    (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (h_arg_2493 : thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β Z o + w.conjugate_integer_family β U₀ o) ≤ τ₀)
    (exists_square_parameter_configuration : ∀ {distinguished_group_element adic_matrix_lifting_of_estimates wz : w.W.M.F}, dist distinguished_group_element (MatrixParameterBounds.Y U₀) ≤ sc.e →
      dist wz (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β X) →
        dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n b E) ≤ sc.e) →
      (∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β U₀) →
        dist (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ sc.e) →
      dist (w.dist_le_of_rare_residue_error P wz) (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) ≤ sc.e →
      dist (w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) (witt_lift_matrix_condition (w.A.res P) Z) ≤ sc.e →
      dist (w.dist_le_of_rare_residue_error P (J.Y X)) (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z)) ^ 2 ≤
        isi_100 (J.Y X) ^ 2 + isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) ^ 2 - 2 * profile_comparison sc.n b a +
          2 * (sc.e * isi_100 (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) +
            (7 * sc.e + 4 * exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) * (isi_100 (J.Y X) + sc.e))) :
    profile_comparison sc.n b a - 1000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      matrix_family_bilinear_form (J.Y X) (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) := by
  obtain ⟨h_loc_8499, hlo_105, -⟩ := uniform_pair_iff.1 hZU
  have int_109 : Loc Z := h_loc_8499.1
  have hω : w.GeneratedFunctionAlgebra sc.ω := J.generated_algebra_of_ideal_bounds
  have he := sc.ramification_index_pos
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hτ := sc.tau_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_eq_1
    have h_loc_21736 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_21736 (by norm_num)
    have h_loc_24669 : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have h_le_5775 : 0 ≤ τ₀ := (ResidueSums.frame_weight_nonneg _).trans h_arg_2493
  set h_loc_15320 := √sc.T with h_arg_593
  have h_loc_1361 : h_loc_15320 ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_loc_23778 : 10 ≤ h_loc_15320 := by
    rw [h_arg_593, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T with h_arg_10443
  have h_le_170 : 0 ≤ φ := Real.sqrt_nonneg _
  have h_ne_zero_883 : φ ≤ 2 * h_loc_15320 := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * h_loc_15320) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [h_arg_10443, exists_uniform_approximation_exponent]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * h_loc_15320) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * h_loc_15320 := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_arg_5451
  set z := MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z with h_arg_4264
  have hx2 : isi_100 x ≤ 2 * h_loc_15320 := J.exists_uniform_weight_power_bound w hX
  have polynomial_differentiation : isi_100 (MatrixParameterBounds.Y U₀) ≤ 2 * h_loc_15320 := MatrixParameterBounds.exists_uniform_weight_power_bound w hlo_105
  have h_mem_1333 : H Z ≤ sc.T := by
    rw [siegel_uniformization_1.H h_loc_8499, w.card_coordinate_extension_1, Nat.cast_pow, Real.log_pow]
    exact J.measure_eq_1
  have hf : isi_100 (witt_lift_matrix_condition w.W Z) ≤ h_loc_15320 := by
    rw [← Real.sqrt_sq (show 0 ≤ isi_100 (witt_lift_matrix_condition w.W Z) from dist_nonneg), local_value_sq_eq int_109]
    exact Real.sqrt_le_sqrt h_mem_1333
  have hz3 : isi_100 z ≤ 3 * h_loc_15320 := by
    have h := ContinuousWeights.dist_translate_scaled_sum (MatrixParameterBounds.Y U₀) (witt_lift_matrix_condition w.W Z) 0 0
    rw [ContinuousWeights.box_zero_eq_top] at h
    show dist z 0 ≤ _
    unfold isi_100 at polynomial_differentiation hf
    linarith
  have hx0 : 0 ≤ isi_100 x := dist_nonneg
  have h_loc_8439 : 0 ≤ isi_100 z := dist_nonneg
  obtain ⟨hr, h_arg_9609, h_arg_14662, h_loc_22674, hBf, hδ, h_loc_18083⟩ := error_ratio_sq_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_mem_1333, hle_120, hT]
  have h_le_3185 : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, hle_120, hT]
  have h_loc_9836 : w.extension_set_of_finset ≤ sc.G / sc.e / 100 := hc.trans (hle_120.trans h_le_3185)
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (Nat.cast_nonneg _) w.card_domain_le_bound
  have h_loc_2004 : w.extension_set_of_finset * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.extension_set_of_finset * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul h_loc_9836 (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have h_mem_621 : w.extension_set_of_finset ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [h_loc_9836, hr]
  obtain ⟨adic_matrix_lifting_of_estimates, hyf, transformed_vector_eigenvalue, h_loc_23864⟩ := com_125.Field.Quantitative_1.exists_rat_of_height_bound w int_109 (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨distinguished_group_element, hya, hda⟩ := MatrixParameterBounds.approx U₀ hlo_105
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.bound_trans_eq
  obtain ⟨wz, hwz, h_arg_9746, h_loc_22551⟩ := com_125.Field.Quantitative_1.uniform_bound_of_generated_algebra w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) h_loc_18083 h_mem_621
    hδ (by linarith) h_arg_14662 h_loc_22674 h_arg_14662 h_loc_2004 hΛ hya hyf
  have h_le_1279 : dist wz z ≤ 3 * sc.e := by
    have h := ContinuousWeights.dist_translate_scaled_sum distinguished_group_element adic_matrix_lifting_of_estimates (MatrixParameterBounds.Y U₀) (witt_lift_matrix_condition w.W Z)
    linarith [dist_triangle wz (distinguished_group_element ⊞₂ adic_matrix_lifting_of_estimates) z]
  have h_analytic_18 : w.WeightedFiberEstimate z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.extension_set_of_finset * (sc.G + 1) + 10 * w.extension_set_of_finset * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_le_1279⟩
  set ρ := sc.e * isi_100 z + (7 * sc.e + 4 * φ) * (isi_100 x + sc.e) with h_arg_4263
  set Q := isi_100 x ^ 2 + isi_100 z ^ 2 - 2 * profile_comparison sc.n b a + 2 * ρ with h_arg_4172
  have hN := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (MatrixParameterBounds.names U₀ hlo_105)) h_loc_22551
  have h_loc_3723 : ∀ P ∈ sc.ω.S, ((∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β X) →
      dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n b E) ≤ sc.e) ∧ (∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_lift_condition_1 P sc.n sc.τ E (w.conjugate_integer_family β U₀) → dist (w.dist_le_of_rare_residue_error P (MatrixParameterBounds.Y U₀)) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.dist_le_of_rare_residue_error P wz) (w.dist_le_of_rare_residue_error P distinguished_group_element ⊞₂ w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) ≤ sc.e ∧
        dist distinguished_group_element adic_matrix_lifting_of_estimates ≤ dist (w.dist_le_of_rare_residue_error P distinguished_group_element) (w.dist_le_of_rare_residue_error P adic_matrix_lifting_of_estimates) + sc.e) →
      dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P z) ^ 2 ≤ Q := fun P hP h =>
    exists_square_parameter_configuration hda h_le_1279 hP h.1.1 h.1.2 h.2.1 (h_loc_23864 P (hω hP))
  have hN' : sc.ω.hol_101 (sc.e + sc.e + sc.e) fun P => dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P z) ≤ √Q :=
    indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (h_loc_3723 P hP h)
  have h_ne_zero_368 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω hN (by linarith)
    have := h_loc_3723 P hP hPQ
    nlinarith [sq_nonneg (dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P z))]
  set r := sc.G / sc.e with h_arg_1849
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_loc_10641 : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h_le_5905 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set configuration_set := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_arg_4352
  have h_le_5045 : 0 ≤ configuration_set := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [h_arg_4352]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + configuration_set + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have h_mem_2016 : sc.G ≤ r := by linarith
  have h_le_1427 : w.extension_set_of_finset ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.card_domain_le_bound.trans h_le_1427
  have polynomial_data_11 := configuration_error_bound hr he hinv hdr h_loc_15926 h_le_1427 (by linarith) h_mem_2016 h_arg_14662 h_le_5045 h_loc_22674
  have h_le_7458 : r ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_loc_1517 := normalized_error_le_quarter he hr h_arg_9609 h_le_7458 polynomial_data_11
  have hd := w.weighted_fiber_comparison (J.approx X hX) h_analytic_18 he hS hS' hK sc.ω hω hN' (by linarith)
  have h_loc_9582 : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hne_106 := profile_comparison_nonneg sc.n b a
  have h_le_5827 : sc.e * isi_100 z ≤ sc.e * (3 * h_loc_15320) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_le_2977 : (7 * sc.e + 4 * φ) * (isi_100 x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * h_loc_15320 + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * h_loc_15320) + 7 * sc.e ^ 2 + 8 * (φ * h_loc_15320) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * h_loc_15320 + sc.e) =
        14 * (sc.e * h_loc_15320) + 7 * sc.e ^ 2 + 8 * (φ * h_loc_15320) + 4 * (sc.e * φ) := by ring
    linarith
  have h_loc_6344 : sc.e * h_loc_15320 ≤ h_loc_15320 / 100 := by nlinarith only [he1, h_loc_23778]
  have intertwine_transformed_operator : sc.e ^ 2 ≤ sc.e * h_loc_15320 := by nlinarith only [he, he1, h_loc_23778]
  have h_loc_3298 : sc.e * φ ≤ φ * h_loc_15320 := by nlinarith only [he1, h_loc_23778, h_le_170]
  have h_surj_15 : φ * h_loc_15320 ≤ 2 * h_loc_15320 ^ 2 := by nlinarith only [h_ne_zero_883, h_loc_23778]
  have h_le_7105 : h_loc_15320 ≤ h_loc_15320 ^ 2 / 10 := by nlinarith only [h_loc_23778]
  have h_le_4468 : isi_100 x ^ 2 ≤ 4 * h_loc_15320 ^ 2 := by nlinarith only [hx2, hx0]
  have h_le_1897 : isi_100 z ^ 2 ≤ 9 * h_loc_15320 ^ 2 := by nlinarith only [hz3, h_loc_8439]
  have h_le_2734 : Q ≤ (7 * h_loc_15320) ^ 2 := by
    rw [h_arg_4172]
    nlinarith only [h_le_4468, h_le_1897, hρ, hne_106, h_loc_6344, intertwine_transformed_operator, h_loc_3298, h_surj_15, h_le_7105, h_loc_23778]
  have hsq : √Q ≤ 7 * h_loc_15320 := (Real.sqrt_le_sqrt h_le_2734).trans_eq (Real.sqrt_sq (by linarith))
  have h_loc_12723 : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_ne_zero_368
    nlinarith only [this]
  have h_loc_117 : sc.e * √Q ≤ 7 * (sc.e * h_loc_15320) := by nlinarith only [hsq, he]
  have hip : matrix_family_bilinear_form x z = (isi_100 x ^ 2 + isi_100 z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * h_loc_15320 * (sc.e + φ) = 1000 * (sc.e * h_loc_15320) + 1000 * (φ * h_loc_15320) := by ring
  rw [hgoal]
  have uniform_local_cover_of_orbit_sum : 0 ≤ sc.e * h_loc_15320 := by positivity
  have h_le_5783 : 0 ≤ φ * h_loc_15320 := mul_nonneg h_le_170 (by linarith)
  linarith only [h_arg_4172, h_loc_12723, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_117, hρ, intertwine_transformed_operator, h_loc_3298, uniform_local_cover_of_orbit_sum, h_le_5783]

theorem FlatUltrafilterModel.joint_uniform_integral_estimate {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc β q b)
    (hc : w.extension_set_of_finset ≤ sc.T) (MatrixParameterBounds : w.InvariantPairApproximation sc β exponents a) {Z X : characteristic_locus → mem_of_coordinate_extension w.D q} {U₀ : characteristic_locus → mem_of_coordinate_extension w.D exponents}
    (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (h_arg_2493 : thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β Z o + w.conjugate_integer_family β U₀ o) ≤ τ₀) :
    profile_comparison sc.n b a - 1000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      matrix_family_bilinear_form (J.Y X) (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) := by
  exact w.invariant_profile_coordinate_comparison J hc MatrixParameterBounds hZU hX h_loc_6163 h_arg_2493 @fun _ _ _ hda h_arg_9746 _ hP h1 h2 h3 h4 =>
    w.galois_joint_uniform_estimate J MatrixParameterBounds hZU hX ((ResidueSums.frame_weight_nonneg _).trans h_arg_2493) h_loc_6163 h_arg_2493 hda h_arg_9746 hP h1 h2 h3 h4

end com_125.Field.Quantitative_1
