module
public import P.CurveLinearIndependenceCondition_M91306

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_curve_height_pos_of_discr_ne_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem log_twice_sq_le_rpow (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_ne_209 : (0 : ℝ) ≤ 2 * M := by positivity
  have hle_124 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div h_ne_209 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hle_124 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast h_ne_209]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem period_height_comparison (hA : sharp_szpiro_condition_1) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : is_period_pair W L) (hS : 0 < complex_curve_height W) :
    0 < period_pair_height L ∧ (period_pair_height L)⁻¹ ≤ 2 * complex_curve_height W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have hei_109 : 0 < (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_loc_876 : 0 < period_pair_height L := hei_109.trans_le h
  refine ⟨h_loc_876, ?_⟩
  rw [inv_le_comm₀ h_loc_876 (by positivity)]
  calc (2 * complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_pair_height L := h

theorem weierstrass_measure_independence : weierstrass_independence_hypothesis := by
  intro h_mem_2554 hCoeff h_arg_9889 h_loc_12608 h_arg_3572 h_loc_13026 δ hδ
  obtain ⟨FilteredCoefficientConditions, mem_of_coeff_mem⟩ := h_arg_9889
  obtain ⟨val_166, h_loc_5678⟩ := h_arg_3572 (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (FilteredCoefficientConditions ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max val_166 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrass_coefficient_condition_1 W a := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  obtain ⟨c, hc1, hcle, hper⟩ := mem_of_coeff_mem W L M f a hΔ hL hM ha hf
  have harnack_imaginary_part : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_le_3096⟩ := h_loc_12608 M f a c L hM hc1 harnack_imaginary_part hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := complex_curve_height_pos_of_discr_ne_zero W hΔ
  obtain ⟨h_loc_876, hinv⟩ := period_height_comparison h_loc_13026 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_lt_1269 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have nor_101 : (c : ℝ) ^ 2 ≤ FilteredCoefficientConditions ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (FilteredCoefficientConditions * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = FilteredCoefficientConditions ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_twice_sq_le_rpow δ hδ M hM) (sq_nonneg _)
  have hP : cusp_form_size f ≤ max val_166 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (h_loc_5678 M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ cusp_form_size f := by
    unfold cusp_form_size
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_lt_833 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_lt_1269]; ring_nf
  have h_le_8188 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_loc_876]
    exact h_le_3096
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := h_le_8188
    _ ≤ 4 * π ^ 2 * (FilteredCoefficientConditions ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max val_166 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (FilteredCoefficientConditions ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max val_166 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [h_lt_833]

end Corollaries_1
