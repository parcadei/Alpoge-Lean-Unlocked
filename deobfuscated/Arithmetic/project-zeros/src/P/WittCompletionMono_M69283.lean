module
public import P.FiniteMeasureScaleBounds_M03453
public import P.InvariantFamilyComparison_M94936
public import P.SiegelUniformizationFstOfProd_M67785
public import P.AnalyticMatrixBoundsMono_M00916

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteMetricBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem witt_completion_mono {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {R o o' : ℝ}
    (h : wit_102 y R o) (ho : o ≤ o') : wit_102 y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem two_le_small_scale_power {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have h_loc_20011 : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) h_loc_20011 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem add_le_ultrascale_power {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_loc_5468 : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  have hx2 := two_le_small_scale_power hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg adj_101 _
  have h_loc_4145 : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have h_le_6587 : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right h_loc_4145 hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [h_loc_5468]; linarith

theorem mul_bound_of_le {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (h_loc_19548 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right h_loc_19548 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem mul_le_div_of_affine_bound {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (h_loc_19548 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right h_loc_19548 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem auxiliary_error_estimate {ε e Λ κ integral_polynomial_hypothesis E6 E8 t r₁ sq o hle_112 m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : integral_polynomial_hypothesis ≤ E8) (abv_100 : E6 ≤ E8) (ht : 1 / t ≤ E8) (h_loc_24171 : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ hle_112) (hm : 1 ≤ m) (h_arg_9673 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + integral_polynomial_hypothesis + 20 * (c * (sq * (o + hle_112)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * hle_112 +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have h_loc_18083 : 100 / t = 100 * (1 / t) := by ring
  have shifted_commutator_sandwich_eq_zero : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have mul_106 : (20 * c) * (sq * hle_112) ≤ (20 * c + 200) * (hle_112 * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_arg_9673 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have scaled_product_le_scaled_sq : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right h_loc_24171 hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have valuation_aeval_eq_one_map : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * hle_112 +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (hle_112 * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have scaled_matrix_intertwining : ε + r₁ * e + r₁ * Λ * κ + integral_polynomial_hypothesis + 20 * (c * (sq * (o + hle_112)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + integral_polynomial_hypothesis + (20 * c) * (sq * o) + (20 * c) * (sq * hle_112) + 20 * E6 +
      100 * (1 / t) := by rw [h_loc_18083]; ring
  rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining]
  linarith

theorem residue_moduli_comparison {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' measure_index_size q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero measure_index_size]
    [NeZero q₁'] (h_le_2761 : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ sc.T)
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le combine_residue_families_1 y Y ε) (hy : dist_le_of_observable_family_close y S Λ e)
    (hS : Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (measure_index_size : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * (measure_index_size : ℝ) * sc.T ^ 4 ≤ q₁')
    (exh_100 : Real.log (∏ _x : AdmissibleScale Φ β r, (q' : ℝ)) + Real.log (∏ _x : AdmissibleScale Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : marked_geometric_fiber)
    (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le combine_residue_families_1 (change_box_modulus v q' y) (change_box_modulus v measure_index_size Y) (ε + e + Λ * com_125.int_to_lex_product (sc.T ^ (-3 : ℝ)) S + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  have h_lt_505 : (0 : ℝ) < (scale_threshold β r : ℝ) := by
    have : 0 < scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  have h_le_5827 : (1 : ℝ) ≤ (scale_threshold β r : ℝ) := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  have h1 := FiniteIndexData.le_smul h (scale_threshold β r : ℝ≥0)
  have h2 := FiniteIndexData.analytic_matrix_bounds_smul_1 (scale_threshold β r : ℝ≥0) hy
  have h3 := complex_period_condition.invariant_family_comparison (Φ := Φ × Fin (r + 1)) (r := coordinates_of_weight_operator β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => measure_index_size) aev_102 v wed_100 (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) exh_100 hnm
  have h4 := FiniteIndexData.le_smul h3 ((scale_threshold β r : ℝ≥0)⁻¹)
  unfold change_box_modulus
  refine FiniteIndexData.family_le_mono h4 ?_
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg (by linarith [aev_102.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h_lt_505.ne', one_mul, one_mul, one_mul]
  have : ((scale_threshold β r : ℝ))⁻¹ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    calc ((scale_threshold β r : ℝ))⁻¹ * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h_le_5827) h_le_2983
      _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := one_mul _
  linarith

end ExtendedRiemannHypothesis_1.FiniteMetricBounds
