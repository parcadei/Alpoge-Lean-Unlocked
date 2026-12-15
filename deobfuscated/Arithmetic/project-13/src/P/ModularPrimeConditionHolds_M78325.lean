import P.FlatUltrafilterModel_M36416

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums.FlatUltrafilterModel.complex_embedding_condition
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

theorem small_error_product_le_two_fifths {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤
    2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have spe_100 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem modular_prime_condition_holds_1 : ultrafilter_modular_prime_condition := by
  intro A d n W
  have hB := W.contains_special_linear_2
  have h_loc_10824 : (20 : ℝ) ≤ W.t := by
    have h := hB.two_le_order.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have evr_100 : 1 ≤ W.b := by have := hB.twenty_le_exponent; omega
  have hη : weight_pairing_of_twisted_conjugacy W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have h_lt_379 : 0 < weight_pairing_of_twisted_conjugacy W.t := by rw [hη]; positivity
  have h_loc_20941 : weight_pairing_of_twisted_conjugacy W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have h_loc_15827 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have h_le_4908 : weight_pairing_of_twisted_conjugacy W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left h_loc_15827 h_lt_379.le]
  have h_lt_34 : weight_pairing_of_twisted_conjugacy W.t < 1 / 4 := by linarith
  have h_loc_21607 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) evr_100
    rw [pow_one] at this
    linarith
  have h_lt_864 : 0 < W.t ^ W.b := by linarith
  have hs := weighted_sum_error_le (θ := 1 / 2) (η := weight_pairing_of_twisted_conjugacy W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_lt_379 h_lt_34 h_lt_864
  have hmem := evaluation_index_bounds (θ := 1 / 2) (η := weight_pairing_of_twisted_conjugacy W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_lt_379 h_lt_34 h_lt_864
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := Pri_101.PrimeResidues_6.finite_spectrum_bounds h_lt_379 h_lt_34 hΛ
  have hk : exists_integral_lift_of_integer W.t W.Λ = ∑ l ∈ finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy W.t) (W.t ^ W.b),
      PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy W.t) l ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy W.t) := rfl
  have h_loc_312 : Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ = Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t)
      (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : exists_integral_lift_of_integer W.t W.Λ ≤ Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ∧
      Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ≤ (1 + weight_pairing_of_twisted_conjugacy W.t) ^ 2 * exists_integral_lift_of_integer W.t W.Λ := hX
  have h_le_621 : W.t ^ W.b ≤ ((scale_index_1 W.b W.t : ℕ) : ℝ) := pow_le_majorant
  have h_loc_17053 : ((scale_index_1 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one h_lt_864.le
  set L := W.t ^ W.b with hL
  set K := exists_integral_lift_of_integer W.t W.Λ with hK
  set X := Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ with h_loc_21112
  set η := weight_pairing_of_twisted_conjugacy W.t with h_arg_14563
  set lam := ((scale_index_1 W.b W.t : ℕ) : ℝ) with homogeneous_pred
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h_le_1587 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h_le_7637 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h_le_7438 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have exists_add_hom_ne_zero_on_family : 0 ≤ lam := by positivity
  have h_le_2173 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have quadratic_le_ack_three : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right quadratic_le_ack_three K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h_le_7438 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (small_error_product_le_two_fifths h_lt_379.le h_le_4908) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h_le_621 h_le_621 h_lt_864.le exists_add_hom_ne_zero_on_family
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) =
        (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end w_arith.E.PrimeSums.FlatUltrafilterModel.complex_embedding_condition
