module
public import P.SizeRoot_M66928
public import P.AnalyticWeierstrassConditionHolds_M10162

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_curve_height_pos_1 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have abv_100 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have integer_ring_criterion_of_saturation : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have valuation_extension_of_approximation : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm abv_100 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [integer_ring_criterion_of_saturation, valuation_extension_of_approximation, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem period_pair_height_bounds (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : is_period_pair W L) (hS : 0 < complex_curve_height W) :
    0 < period_pair_height L ∧ (period_pair_height L)⁻¹ ≤ 2 * complex_curve_height W ^ (1 / 6 : ℝ) := by
  have h := weierstrass_statement W L hL
  have hpos : 0 < complex_curve_height W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hei_109 : 0 < (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_loc_876 : 0 < period_pair_height L := hei_109.trans_le h
  refine ⟨h_loc_876, ?_⟩
  rw [inv_le_comm₀ h_loc_876 (by positivity)]
  calc (2 * complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_pair_height L := h

private theorem log_two_mul_le (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) first_period_eq.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem integral_weierstrass_bound_of_measure (h_arg_9889 : exists_period_pair_with_log_bound) (h_arg_3572 : cusp_form_size_bound_of_admissible_coeffs) : period_vanishing_order_bound := by
  intro W L M f ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrass_coefficient_condition_1 W a := weierstrass_analyticity W hΔ stable_subspace_of_commuting_span
  obtain ⟨c, hc1, hcle, hper⟩ := h_arg_9889 W L M f a hΔ hL hM ha hf
  have harnack_imaginary_part : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_le_3096⟩ := weierstrass_condition_holds M f a c L hM hc1 harnack_imaginary_part hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := complex_curve_height_pos_1 W hΔ
  obtain ⟨h_loc_876, hinv⟩ := period_pair_height_bounds _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_le_2254 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have nor_101 : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have h_loc_5194 : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact log_two_mul_le M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : cusp_form_size f ≤ 10 * M * (1 + log M) ^ 4 :=
    h_arg_3572 M f a hM hf (analytic_weierstrass_condition_holds W a ha)
  have hP0 : 0 ≤ cusp_form_size f := by
    unfold cusp_form_size
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_le_8188 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_loc_876]
    exact h_le_3096
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := h_le_8188
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end Corollaries_1
