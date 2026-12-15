module
public import P.DistMidSqLe_M89966

@[expose] public section

open scoped NNReal
namespace com_125
open Ari_102 Ari_102.MetricCone

theorem distance_of_approx_additivity {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (A B F : X) {T : ℝ} (hT : 100 ≤ T)
    (hA : isi_100 A ^ 2 ≤ T + 1) (hB : isi_100 B ^ 2 ≤ T + 1)
    (hΔ : matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F ≤ 3 * (T ^ 20)⁻¹) :
    dist ((A ⊞₂ (⌈T ^ 3⌉₊ : ℝ≥0) • F) ⊞₂ (B ⊞₂ (⌈T ^ 3⌉₊ : ℝ≥0) • F))
      ((A ⊞₂ B) ⊞₂ (2 * ⌈T ^ 3⌉₊ : ℝ≥0) • F) ≤ (T ^ 3)⁻¹ / 2 := by
  have adj_101 : 0 < T := by linarith
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with h_arg_1849
  set d := dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) with h_arg_11332
  have has_matrix_derivative_at_ratio : 0 ≤ d := dist_nonneg
  have hr : (r : ℝ) ≤ T ^ 3 + 1 := by
    rw [h_arg_1849, NNReal.coe_natCast]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr0 : (0 : ℝ) ≤ r := r.2
  have hnA : isi_100 A ≤ √(T + 1) := Real.le_sqrt_of_sq_le hA
  have hnB : isi_100 B ≤ √(T + 1) := Real.le_sqrt_of_sq_le hB
  have hAB : dist A B ≤ 2 * √(T + 1) := by
    have h1 : dist A B ≤ dist A 0 + dist 0 B := dist_triangle A 0 B
    have h2 : dist A 0 = isi_100 A := rfl
    have h3 : dist 0 B = isi_100 B := by rw [dist_comm]; rfl
    linarith
  have h_loc_3471 := dist_add_pairing_identity A B F r
  rw [← h_arg_11332] at h_loc_3471
  have hq : (r : ℝ) * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F) ≤ (T ^ 3 + 1) * (3 * (T ^ 20)⁻¹) := by
    have h1 : (r : ℝ) * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F) ≤ (r : ℝ) * (3 * (T ^ 20)⁻¹) :=
      mul_le_mul_of_nonneg_left hΔ hr0
    have h2 : (r : ℝ) * (3 * (T ^ 20)⁻¹) ≤ (T ^ 3 + 1) * (3 * (T ^ 20)⁻¹) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    linarith
  have hs := Real.sqrt_le_sqrt hq
  have hsq : d ^ 2 ≤ 8 * √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) := by
    have h1 : 4 * dist A B * √((r : ℝ) * (matrix_family_bilinear_form (A ⊞₂ B) F - matrix_family_bilinear_form A F - matrix_family_bilinear_form B F)) ≤
        4 * (2 * √(T + 1)) * √((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hAB (by norm_num)) hs (Real.sqrt_nonneg _) (by positivity)
    have h2 : 4 * (2 * √(T + 1)) * √((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) =
        8 * √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ T + 1 by positivity) ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))]; ring
    linarith
  have combined_bound_eq : (100 : ℝ) * T ^ 3 ≤ T ^ 4 := by
    have := mul_le_mul_of_nonneg_right hT (pow_nonneg adj_101.le 3)
    calc (100 : ℝ) * T ^ 3 ≤ T * T ^ 3 := this
      _ = T ^ 4 := by ring
  have h_le_615 : T ≤ T ^ 3 := by
    have h1 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    calc T ≤ T * T ^ 2 := le_mul_of_one_le_right adj_101.le h1
      _ = T ^ 3 := by ring
  have exists_mvpolynomial_of_bivariate : (T + 1) * (T ^ 3 + 1) ≤ 2 * T ^ 4 := by linarith [combined_bound_eq, h_le_615]
  have integral_base_eq : (6144 : ℝ) ≤ T ^ 4 := by
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at this
    linarith
  have hy : (T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) ≤ ((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2 := by
    have e1 : (T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹)) = 3 * ((T + 1) * (T ^ 3 + 1)) / T ^ 20 := by
      field_simp
    have e2 : ((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2 = 1 / (1024 * T ^ 12) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h_lt_382 : 3 * ((T + 1) * (T ^ 3 + 1)) * (1024 * T ^ 12) ≤ 6144 * T ^ 16 := by
      have := mul_le_mul_of_nonneg_right exists_mvpolynomial_of_bivariate (show 0 ≤ 3 * 1024 * T ^ 12 by positivity)
      nlinarith [this]
    have h_le_6587 : 6144 * T ^ 16 ≤ T ^ 4 * T ^ 16 := mul_le_mul_of_nonneg_right integral_base_eq (by positivity)
    have : T ^ 4 * T ^ 16 = 1 * T ^ 20 := by ring
    linarith
  have hsy : √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) ≤ (((T ^ 3)⁻¹ / 2) ^ 2) / 8 := by
    calc √((T + 1) * ((T ^ 3 + 1) * (3 * (T ^ 20)⁻¹))) ≤ √(((((T ^ 3)⁻¹ / 2) ^ 2) / 8) ^ 2) :=
          Real.sqrt_le_sqrt hy
      _ = (((T ^ 3)⁻¹ / 2) ^ 2) / 8 := Real.sqrt_sq (by positivity)
  have has_deriv_at_linear_mul_difference : d ^ 2 ≤ ((T ^ 3)⁻¹ / 2) ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ has_matrix_derivative_at_ratio (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp has_deriv_at_linear_mul_difference

end com_125
