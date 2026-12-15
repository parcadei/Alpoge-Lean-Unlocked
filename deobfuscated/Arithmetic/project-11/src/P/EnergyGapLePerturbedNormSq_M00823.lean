import P.CurveEquationBounds_M10611
import P.Value_M39105
import P.ParameterExpressionLePow_M70076
import P.ExistsBoundedCounterexampleCondition_M09888
import P.ExistsDenominatorOfPolynomialRelation_M62953
import P.TowerHeightConditionOfExtensionBounds_M17647
import P.NumberFieldExtensionConditionHolds_M70179
import P.IndexedPresentationEstimate_M27072
import P.ExistsClearedNumerator_M82995
import P.LieWordFunctionalOfDecomposition_M64199
import P.HeightZero_M96308
import P.ExistsQuarticDuplicationMatrix_M57201
import P.PlacewiseAbsoluteValueBoundHolds_M36400

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith w_arith.ArithmeticCoordinates
open NumberField PlaneModel_1 NumberFieldPlaces_1

theorem number_field_extension_condition_holds_10 : bivariate_point_height_alternative :=
  integer_ring_field_property exponent_growth placewise_absolute_value_bound_holds_1
    (tower_height_condition_of_extension_bounds integral_integer_criterion_1 number_field_extension_condition_holds_9 (intermediate_field_height_of_extension number_field_extension_condition_holds_9) placewise_absolute_value_bound_holds_1 exists_cleared_numerator)
    height_bound_or_specialized_root exists_denominator_of_polynomial_relation prime_ideal_approximation

theorem energy_gap_le_perturbed_norm_sq : GaloisEquivariantPlaneData := by
  intro d δ K _ _ i G H hd hG h_loc_13586 hH P hP j
  obtain ⟨N, h_le_1458, G', α, β, lam, hD, hS, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := number_field_extension_condition_holds_10 δ K i G H hG h_loc_13586 hH
  rw [hd] at hS exists_ad_nilpotent_eigenvector_of_row_pairings
  have hT := weighted_polynomial_hom (28 * δ ^ 9) N d K hd G' α β lam hD
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h_le_1458
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_ne_zero_173 : 0 ≤ H := (ht_nonneg_of_number_field _).trans (hH 0)
  have hL := log_abs_discr_nonneg_2 K
  have h_loc_7233 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have h_mem_2286 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h_mem_2286 hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ h_mem_2286 hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS exists_ad_nilpotent_eigenvector_of_row_pairings
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' exists_ad_nilpotent_eigenvector_of_row_pairings
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB h_mem_2286
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases exists_ad_nilpotent_eigenvector_of_row_pairings P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX h_ne_zero_173 hL (pow_nonneg h_mem_2286 e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [ht_nonneg_of_number_field t]) (by positivity)))

end ExplicitBounds_1.ArithmeticCoordinates
