module
public import P.DomainWeightFiberBound_M34272
public import P.UniformDomainMapEstimate_M21736
public import P.NegMulErrorBound_M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.SignedMeasurePairings

open ExtendedRiemannHypothesis_1.Filter
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem le_thousandth_root_of_pow_le {a T : ℝ} (ha : 0 ≤ a) (h : a ^ 1000 ≤ T) : a ≤ T ^ (1 / 1000 : ℝ) := by
  calc a = (a ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem inv_scale_le_neg_mul_error (sc : RationalUltrascale) (hT : 62500 ≤ sc.T) : 250 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  have adj_101 : 0 < sc.T := by linarith
  have hs : (250 : ℝ) ≤ Real.sqrt sc.T := by
    have := Real.abs_le_sqrt (show (250 : ℝ) ^ 2 ≤ sc.T by norm_num; linarith)
    rwa [abs_of_pos (by norm_num)] at this
  have commuting_matrix_polynomial_relation : 0 < Real.sqrt sc.T := by linarith
  have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : 250 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg adj_101.le, ← Real.sqrt_eq_rpow, div_le_iff₀ adj_101]
    have h_loc_23778 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
    calc (250 : ℝ) ≤ Real.sqrt sc.T := hs
      _ = (Real.sqrt sc.T)⁻¹ * sc.T := by
        rw [eq_inv_mul_iff_mul_eq₀ commuting_matrix_polynomial_relation.ne']; exact h_loc_23778
  exact h2.trans h1

theorem inv_sq_le_neg_mul_error (sc : RationalUltrascale) (hT : 100 ≤ sc.T) : 2 * (sc.T ^ 2)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  have adj_101 : 0 < sc.T := by linarith
  have hi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have mul_vec_mem_kernel : 0 ≤ sc.T⁻¹ := inv_nonneg.mpr adj_101.le
  have h1 : sc.T ^ (-1 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have e : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
  rw [e]
  nlinarith

theorem log_inv_ratio_le_sq {o a Θ : ℝ} (ho : 0 < o) (ha : 1 ≤ a) (hlo : Real.log o⁻¹ ≤ Θ)
    (h_mem_2084 : a ≤ Θ ^ 2 / 2) (hΘ : 100 ≤ Θ) : Real.log (o / a)⁻¹ ≤ Θ ^ 2 := by
  have ha0 : 0 < a := by linarith
  rw [inv_div, div_eq_mul_inv, Real.log_mul ha0.ne' (inv_pos.mpr ho).ne']
  have : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  nlinarith

theorem one_le_scale_product {A κ Θ : ℝ} {j C : ℕ} (hΘ : 100 ≤ Θ) (hA : 1 ≤ A) (h_loc_10252 : Real.log A ≤ Θ) (integral_finset : 1 ≤ C)
    (h_loc_16224 : (C : ℝ) ≤ Θ) (h_le_1469 : 1 ≤ κ) (h_loc_6687 : κ ≤ Θ) (hj1 : 1 ≤ j) (h_arg_1891 : (j : ℝ) ≤ Θ) :
    1 ≤ A * (C : ℝ) ^ j * (κ * j) ^ C ∧ Real.log (3 * (A * (C : ℝ) ^ j * (κ * j) ^ C)) ≤ 4 * Θ ^ 3 := by
  have h_le_8029 : (1 : ℝ) ≤ C := by exact_mod_cast integral_finset
  have h_lt_759 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h_loc_506 : 1 ≤ κ * j := one_le_mul_of_one_le_of_one_le h_le_1469 h_lt_759
  have hP1 : 1 ≤ (C : ℝ) ^ j := one_le_pow₀ h_le_8029
  have hP2 : 1 ≤ (κ * j) ^ C := one_le_pow₀ h_loc_506
  have h_loc_6647 : 1 ≤ A * (C : ℝ) ^ j := one_le_mul_of_one_le_of_one_le hA hP1
  refine ⟨one_le_mul_of_one_le_of_one_le h_loc_6647 hP2, ?_⟩
  have n1 : A * (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos h_loc_6647).ne'
  have power_growth_estimate_of_le_pow : (κ * j) ^ C ≠ 0 := (lt_of_lt_of_le one_pos hP2).ne'
  have polynomial_bound_by_sixth_power : A * (C : ℝ) ^ j * (κ * j) ^ C ≠ 0 := mul_ne_zero n1 power_growth_estimate_of_le_pow
  have eight_mul_sq_le_add_three_cube : A ≠ 0 := by linarith
  have mixed_sum_le_cube : (C : ℝ) ^ j ≠ 0 := (lt_of_lt_of_le one_pos hP1).ne'
  rw [Real.log_mul (by norm_num) polynomial_bound_by_sixth_power, Real.log_mul n1 power_growth_estimate_of_le_pow, Real.log_mul eight_mul_sq_le_add_three_cube mixed_sum_le_cube, Real.log_pow, Real.log_pow]
  have exi_119 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_le_120 : Real.log C ≤ Θ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_2126 : Real.log (κ * j) ≤ Θ ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < κ * j by linarith)
    have : κ * j ≤ Θ * Θ := mul_le_mul h_loc_6687 h_arg_1891 (by linarith) (by linarith)
    nlinarith
  have h_le_4242 : 0 ≤ Real.log C := Real.log_nonneg h_le_8029
  have h_le_4569 : 0 ≤ Real.log (κ * j) := Real.log_nonneg h_loc_506
  have e1 : (j : ℝ) * Real.log C ≤ Θ * Θ := mul_le_mul h_arg_1891 h_le_120 h_le_4242 (by linarith)
  have e2 : (C : ℝ) * Real.log (κ * j) ≤ Θ * Θ ^ 2 := mul_le_mul h_loc_16224 h_le_2126 h_le_4569 (by linarith)
  have bracket_quadratic_form_le : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have definable_formula_exists_arrays : Θ ≤ Θ ^ 3 := by nlinarith
  have eva_104 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have definable_exists_finite_coefficient_data : (2 : ℝ) ≤ Θ ^ 3 := by nlinarith
  linarith

theorem rare_error_frame_bound {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range Θ δ : ℝ} (h1 : 1 ≤ valuation_range)
    (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hΘ : 100 ≤ Θ) (h_le_3811 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2)
    (h_loc_16046 : Real.log (3 * valuation_range) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h_le_3242 : Real.log δ⁻¹ ≤ Θ ^ 2)
    (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (hX : siegel_uniformization_1 X) :
    ∃ u : w.A.M.F, filtration_level_condition u (Θ ^ 8) ∧ dist u (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ δ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_loc_3391 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_le_6533 : 0 < σ := by linarith
  have hH : Ari_102.PrimeLocalAnalysis.H X ≤ σ ^ 2 := by
    have hb := ExtendedRiemannHypothesis_1.Filter.FiniteSetMeasure_2.uniform_domain_map_estimate hinj h1 hR X hX
    have hlo_200 : 0 ≤ Real.log (3 * valuation_range) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_le_3811 h_loc_16046 hlo_200 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have spe_100 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  obtain ⟨y, hy, h_loc_14963, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates (Z := X) hX.1 hσ1 hδ hδ1 hH
  refine ⟨y, hy.range.mono ?_, h_loc_14963⟩
  have hL : Real.log (σ / δ) = Real.log σ + Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul h_le_6533.ne' (inv_pos.mpr hδ).ne']
  have h_loc_9039 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_6533
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have abv_100 : 0 ≤ Θ ^ 6 := by positivity
  calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 3) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 120 * Θ ^ 6 := by rw [hσ]; ring
    _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right (by nlinarith) abv_100
    _ = Θ ^ 8 := by ring

theorem domain_weight_vector_estimate {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {valuation_range Θ δ : ℝ} (h1 : 1 ≤ valuation_range)
    (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hΘ : 100 ≤ Θ) (hm1 : 1 ≤ m) (h_loc_10017 : (m : ℝ) ≤ Θ)
    (h_le_3811 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2) (h_loc_16046 : Real.log (3 * valuation_range) ≤ 4 * Θ ^ 3) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h_le_3242 : Real.log δ⁻¹ ≤ Θ ^ 2) (v : marked_geometric_fiber) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (hX : siegel_uniformization_1 X) :
    ∃ u : w.A.M.F, filtration_level_condition u (Θ ^ 10) ∧ dist u ((invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y X) ≤ δ := by
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 2 * Θ ^ 3 := ⟨_, rfl⟩
  have h_loc_3391 : (100 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have h_le_6533 : 0 < σ := by linarith
  have h_lt_1193 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ σ ^ 2 := by
    have hlo_200 : 0 ≤ Real.log (3 * valuation_range) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) * Real.log (3 * valuation_range) ≤ 2 * Θ ^ 2 * (4 * Θ ^ 3) :=
      mul_le_mul h_le_3811 h_loc_16046 hlo_200 (by positivity)
    have e2 : σ ^ 2 = Θ * (4 * Θ ^ 5) := by rw [hσ]; ring
    have spe_100 : 2 * Θ ^ 2 * (4 * Θ ^ 3) = 8 * Θ ^ 5 := by ring
    have h5 : 0 ≤ Θ ^ 5 := by positivity
    nlinarith
  have prime_bound_le : 0 < δ / m := div_pos hδ hm0
  have h_le_7635 : δ / m ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.domain_weight_fiber_bound (w := w) hinj h1 hR v 1 hσ1 h_lt_1193 prime_bound_le h_le_7635
  obtain ⟨u, hu, hd⟩ := h X hX
  have hL : Real.log (σ / (δ / m)) = Real.log σ + Real.log m + Real.log δ⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv, Real.log_mul (mul_pos h_le_6533 hm0).ne' (inv_pos.mpr hδ).ne',
      Real.log_mul h_le_6533.ne' hm0.ne']
  have h_loc_9039 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_6533
  have hlm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hA : 1 + Real.log (σ / (δ / m)) ≤ 3 * Θ ^ 3 := by
    rw [hL]
    have : Θ + Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
    linarith
  have hr : ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m))))) ≤ Θ ^ 10 := by
    rw [NNReal.coe_one, one_mul]
    have shifted_commutator_sandwich_eq_zero : 20 * σ * (1 + Real.log (σ / (δ / m))) ≤ 20 * σ * (3 * Θ ^ 3) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_ne_zero_861 : 0 ≤ 20 * σ * (1 + Real.log (σ / (δ / m))) := by
      have : 0 ≤ Real.log (σ / (δ / m)) := by
        rw [hL]
        have a1 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
        have a2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg h_le_2578
        have a3 : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
        linarith
      positivity
    have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / (δ / m)))) ≤ Θ * (20 * σ * (3 * Θ ^ 3)) :=
      mul_le_mul h_loc_10017 shifted_commutator_sandwich_eq_zero h_ne_zero_861 (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Θ * (20 * σ * (3 * Θ ^ 3)) = 120 * Θ ^ 7 := by rw [hσ]; ring
    have h7 : 0 ≤ Θ ^ 7 := by positivity
    have scaled_product_le_scaled_sq : 120 * Θ ^ 7 ≤ Θ ^ 10 := by
      have frame_sub_ne_zero : Θ ^ 10 = Θ ^ 3 * Θ ^ 7 := by ring
      have h120 : (120 : ℝ) ≤ Θ ^ 3 := by nlinarith
      rw [frame_sub_ne_zero]; exact mul_le_mul_of_nonneg_right h120 h7
    linarith
  refine ⟨u, hu.mono hr, ?_⟩
  change dist u ((1 : ℝ≥0) • (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y X) ≤ ((1 : ℝ≥0) : ℝ) * ((m : ℝ) * (δ / m)) at hd
  have e : (m : ℝ) * (δ / m) = δ := by field_simp
  rw [one_smul, NNReal.coe_one, one_mul, e] at hd
  exact hd

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.SignedMeasurePairings

