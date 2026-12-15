import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.ExistsIntegralAdjointSeparator_M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

open residue_matrix_condition_6

namespace NumberFieldExtension_2

theorem explicit_growth_bound (n c κ k X d h : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k) (hX : 1 ≤ X)
    (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ k) (log_height_linear_family : 0 ≤ h) (hh : h ≤ X * Real.log (6 * n))
    (hIE : n ≤ c * (d * (1 + h)) ^ κ) :
    n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  have hy : (6 : ℝ) ≤ 6 * n := by linarith
  have hy0 : (0 : ℝ) ≤ 6 * n := by linarith
  have h_loc_12726 : 1 ≤ Real.log (6 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hε : (0 : ℝ) < 1 / (2 * κ) := by positivity
  have h_loc_5194 : Real.log (6 * n) ≤ 2 * κ * (6 * n) ^ (1 / (2 * κ)) := by
    have := Real.log_le_rpow_div hy0 hε
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  set r : ℝ := (6 * n) ^ (1 / (2 * κ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hy0 _
  have h1 : d * (1 + h) ≤ (4 * κ * k * X) * r := by
    have a1 : 1 + h ≤ 2 * (X * Real.log (6 * n)) := by nlinarith
    have a2 : 2 * (X * Real.log (6 * n)) ≤ 2 * (X * (2 * κ * r)) := by
      have := mul_le_mul_of_nonneg_left h_loc_5194 (by linarith : (0 : ℝ) ≤ X)
      linarith
    have a3 : 0 ≤ 2 * (X * (2 * κ * r)) := by positivity
    calc d * (1 + h) ≤ k * (2 * (X * (2 * κ * r))) :=
          mul_le_mul hd (a1.trans a2) (by linarith) (by linarith)
      _ = (4 * κ * k * X) * r := by ring
  have analytic_polynomial_condition_of_special_linear : 0 ≤ 4 * κ * k * X := by positivity
  have h2 : n ≤ c * ((4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ)) := by
    have e1 : ((4 * κ * k * X) * r) ^ κ = (4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow analytic_polynomial_condition_of_special_linear hr0, hr, ← Real.rpow_mul hy0]
      congr 2
      field_simp
    rw [← e1]
    refine hIE.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  set P : ℝ := (4 * κ * k * X) ^ κ with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg analytic_polynomial_condition_of_special_linear _
  set s : ℝ := (6 * n) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0 _
  have det_eq_weight_two_minor : s ^ 2 = 6 * n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have h3 : n ^ 2 ≤ (c * (P * s)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h4 : n * n ≤ (6 * c ^ 2 * P ^ 2) * n := by
    calc n * n = n ^ 2 := by ring
      _ ≤ (c * (P * s)) ^ 2 := h3
      _ = c ^ 2 * P ^ 2 * s ^ 2 := by ring
      _ = (6 * c ^ 2 * P ^ 2) * n := by rw [det_eq_weight_two_minor]; ring
  have h5 : n ≤ 6 * c ^ 2 * P ^ 2 := le_of_mul_le_mul_right h4 (by linarith)
  have abv_100 : P ^ 2 = (4 * κ * k * X) ^ (2 * κ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul analytic_polynomial_condition_of_special_linear]; congr 1; push_cast; ring
  have h7 : (4 * κ * k * X) ^ (2 * κ) ≤ (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
    refine Real.rpow_le_rpow analytic_polynomial_condition_of_special_linear ?_ (by linarith)
    have : 0 ≤ 2 * κ * X * k := by positivity
    nlinarith
  calc n ≤ 6 * c ^ 2 * P ^ 2 := h5
    _ ≤ _ := by rw [abv_100]; exact mul_le_mul_of_nonneg_left h7 (by positivity)

theorem affine_height_nonneg_2 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ affineHeight_1 t := by
  unfold affineHeight_1 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) := IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem degree_le_admissible_bound {A : ℝ} (hA : 1 ≤ A) (B d : ℕ) : (d : ℝ) ≤ (is_admissible_complex_vector A B d : ℝ) := by
  unfold is_admissible_complex_vector
  refine le_trans ?_ (Nat.le_ceil _)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have abv_100 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : 6 * (d : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := le_self_pow₀ abv_100 (by omega)
  nlinarith

end NumberFieldExtension_2

open NumberFieldExtension_2 in
theorem modular_weierstrass_integrality : residue_matrix_condition_6.F.dedekind_weierstrass_of_integrality := by
  intro h0 A B c κ hA hU hc hκ hIE K _ _ W _ N h_loc_15807 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_loc_15426 : (1024 : ℝ) ≤ (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast admissible_bound_ge_thousand_twenty_four hA B hd
  have hdk := degree_le_admissible_bound hA B (Module.finrank ℚ K)
  have h_loc_7060 := hIE K W N h_loc_15807 hS
  have h_loc_19828 := h0 A B hA hU K W N hS
  generalize shifted_commutator_sandwich_eq_zero = e at h_loc_19828 ⊢
  set k : ℝ := (is_admissible_complex_vector A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have ten_101 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [ten_101]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_loc_19828 with h1 | h2
  · have h_loc_21736 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have int_109 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have matrix_submodule_bound_combined : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans matrix_submodule_bound_combined
    have map_zeta_ratio : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans int_109
    have hZ2 := Real.self_le_rpow_of_one_le map_zeta_ratio (by linarith : (1 : ℝ) ≤ 2 * κ)
    have nor_101 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have log_height_linear_family : 0 ≤ affineHeight_1 W.j := affine_height_nonneg_2 _
    exact explicit_growth_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk log_height_linear_family h2 h_loc_7060


end residue_matrix_condition_6.F
