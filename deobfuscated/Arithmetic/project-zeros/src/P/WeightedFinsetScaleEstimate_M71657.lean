module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.FinitePowerBounds

theorem weighted_finset_scale_estimate {ι : Type} (S : Finset ι) (wt cont_diff_at_smul_fderiv_apply : ι → ℝ) {T β N z ε extension_set_of_finset exists_ring_maps_with_nilpotent_images E₀ h_le_6674 : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (extension_size_le : 1 ≤ extension_set_of_finset) (h_lt_1085 : extension_set_of_finset ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (h_arg_4032 : 1 ≤ h_le_6674) (h_loc_8439 : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (eval2_smul_of_is_homogeneous : ∀ p ∈ S, 0 ≤ cont_diff_at_smul_fderiv_apply p)
    (h_le_1408 : 0 ≤ E₀) (h_loc_16118 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (h_le_6674 * N)) (h_ne_zero_1158 : 0 ≤ exists_ring_maps_with_nilpotent_images)
    (hlo_166 : exists_ring_maps_with_nilpotent_images ≤ ∑ p ∈ S, wt p * (min (cont_diff_at_smul_fderiv_apply p) (β * T) * Real.sqrt (h_le_6674 * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * exists_ring_maps_with_nilpotent_images + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + 1 / T ^ 20) * Real.sqrt (h_le_6674 * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * exists_ring_maps_with_nilpotent_images ≤
      N * ∑ p ∈ S, wt p * (h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * Real.sqrt z + β / T ^ 3)) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_loc_15926 : 0 ≤ extension_set_of_finset := by linarith
  have h_loc_1976 : extension_set_of_finset ^ 2 ≤ T := (pow_le_pow_right₀ extension_size_le (by norm_num : 2 ≤ 10)).trans h_lt_1085
  have h_le_4148 : extension_set_of_finset ≤ T := by
    have : extension_set_of_finset ≤ extension_set_of_finset ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ h_le_6674 * N := by nlinarith
  have h_le_6081 : 0 ≤ h_le_6674 * N := by linarith
  have harnack_imaginary_part : 1 ≤ Real.sqrt (h_le_6674 * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have polynomial_differentiation : Real.sqrt (h_le_6674 * N) ^ 2 = h_le_6674 * N := Real.sq_sqrt h_le_6081
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have h_loc_23778 : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq adj_101.le
  have hsq : Real.sqrt (h_le_6674 * N * z) = Real.sqrt (h_le_6674 * N) * Real.sqrt z := Real.sqrt_mul h_le_6081 z
  rw [hsq] at hlo_166
  rw [one_div]
  have h_mem_1604 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ pol_110 hk
  have h_loc_8817 : 1 ≤ T ^ k := one_le_pow₀ pol_110
  have h_le_6587 : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) h_mem_1604 5
  have h_le_5915 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ h_loc_8817 (by norm_num)
  have h_mem_1520 : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) h_le_6587
  have h_loc_19958 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) h_le_5915
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have prime_bound_le : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (h_le_6674 * N) with h_arg_1638
  set s := Real.sqrt z with h_arg_4937
  set u := (T ^ 20)⁻¹ with h_arg_6372
  set F := ((T ^ k) ^ 5)⁻¹ with h_arg_6082
  set δ := ((T ^ k) ^ 20)⁻¹ with h_arg_4088
  have ha0 : 0 ≤ a := by linarith
  have h_le_3817 : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have abv_100 : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right h_le_3817 abv_100
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F ≤ 430 * T * u := by
    have e1 : extension_set_of_finset * δ ≤ T * u := mul_le_mul h_le_4148 (h_loc_19958.trans h_mem_1520) prime_bound_le adj_101.le
    have e2 : extension_set_of_finset ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right h_loc_1976 hu0.le
    have spe_100 : extension_set_of_finset * F ≤ T * u := mul_le_mul h_le_4148 h_mem_1520 hF0 adj_101.le
    linarith
  have h_loc_24386 : 0 ≤ 340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F := by
    have := mul_nonneg h_loc_15926 prime_bound_le
    have := mul_nonneg (sq_nonneg extension_set_of_finset) hu0.le
    have := mul_nonneg h_loc_15926 hF0
    linarith
  have h_le_7900 : (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 5 ≤ 1 := by
    calc (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have h_le_1474 : (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 2 * T ^ 3
        = (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 5 := by ring
      _ ≤ 1 := h_le_7900
  have h_le_3251 : 30 * δ + 80 * extension_set_of_finset ^ 2 * u * a + 310 * extension_set_of_finset * δ + 10 * extension_set_of_finset * E₀ ≤
      (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * a := by
    have r1 := mul_nonneg prime_bound_le (sub_nonneg.2 extension_size_le)
    have r2 := mul_nonneg (mul_nonneg h_loc_15926 prime_bound_le) (sub_nonneg.2 harnack_imaginary_part)
    have add_le_mul_add_div : extension_set_of_finset * E₀ ≤ extension_set_of_finset * (F * a) := mul_le_mul_of_nonneg_left h_loc_16118 h_loc_15926
    nlinarith
  have h_loc_5629 : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ cont_diff_at_smul_fderiv_apply p → m ≤ β * T →
      (30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 par_101
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * extension_set_of_finset ^ 2 * ε * (h_le_6674 * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) h_le_6081) hs0
    have scaled_corrections_mem_valuation_subring : 80 * extension_set_of_finset ^ 2 * ε * a * (m * (a * s)) ≤ N * h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s) := by
      calc 80 * extension_set_of_finset ^ 2 * ε * a * (m * (a * s)) = (80 * extension_set_of_finset ^ 2 * ε * (h_le_6674 * N) * s) * m := by
            rw [← polynomial_differentiation]; ring
        _ ≤ (80 * extension_set_of_finset ^ 2 * ε * (h_le_6674 * N) * s) * cont_diff_at_smul_fderiv_apply p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s) := by ring
    have h_mem_2083 : 0 ≤ β * T := mul_nonneg hβ adj_101.le
    have BinaryPolynomial_1 : (30 * δ + 80 * extension_set_of_finset ^ 2 * u * a + 310 * extension_set_of_finset * δ + 10 * extension_set_of_finset * E₀) * (m * (a * s)) ≤
        N * h_le_6674 * (β / T ^ 3) := by
      calc (30 * δ + 80 * extension_set_of_finset ^ 2 * u * a + 310 * extension_set_of_finset * δ + 10 * extension_set_of_finset * E₀) * (m * (a * s))
          ≤ ((340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right h_le_3251 hmas
        _ = (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * (h_le_6674 * N) * (m * s) := by
            rw [← polynomial_differentiation]; ring
        _ ≤ (340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * (h_le_6674 * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul par_101 h_loc_23778 hs0 h_mem_2083) (mul_nonneg h_loc_24386 h_le_6081)
        _ = (h_le_6674 * N * β) * ((340 * extension_set_of_finset * δ + 80 * extension_set_of_finset ^ 2 * u + 10 * extension_set_of_finset * F) * T ^ 2) := by ring
        _ ≤ (h_le_6674 * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left h_le_1474 (mul_nonneg h_le_6081 hβ)
        _ = N * h_le_6674 * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * extension_set_of_finset ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * extension_set_of_finset ^ 2 * u * a + 310 * extension_set_of_finset * δ + 10 * extension_set_of_finset * E₀) * (m * (a * s)) := by ring
      _ ≤ N * h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s) + N * h_le_6674 * (β / T ^ 3) := add_le_add scaled_corrections_mem_valuation_subring BinaryPolynomial_1
      _ = N * (h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s + β / T ^ 3)) := by ring
  have analytic_geometry : 0 ≤ 30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg h_loc_15926 (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) h_loc_15926) h2
    linarith
  calc 30 * δ * exists_ring_maps_with_nilpotent_images + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ) * exists_ring_maps_with_nilpotent_images
      = (30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ)) * exists_ring_maps_with_nilpotent_images := by ring
    _ ≤ (30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (cont_diff_at_smul_fderiv_apply p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left hlo_166 analytic_geometry
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * extension_set_of_finset * (2 * (4 * extension_set_of_finset * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (cont_diff_at_smul_fderiv_apply p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact h_loc_5629 p hp _ (le_min (eval2_smul_of_is_homogeneous p hp) (mul_nonneg hβ adj_101.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (h_le_6674 * (80 * extension_set_of_finset ^ 2 * ε * cont_diff_at_smul_fderiv_apply p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end com_125.Field.Quantitative_1.FinitePowerBounds
