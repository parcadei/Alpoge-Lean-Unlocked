import P.AbsPowerBound_M23956

noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

def natural_number_bound_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n),
  ((scale_index_1 W.index_2 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ exists_integral_lift_of_integer W.scale W.prime_window_values ∧
  exists_integral_lift_of_integer W.scale W.prime_window_values ≤ Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values ≤ (1 + 3 / W.prime_family_weight_1 ^ 2) * exists_integral_lift_of_integer W.scale W.prime_window_values ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.scale) W.prime_window_values ≤
    2 / 5 * ((scale_index_1 W.index_2 W.scale : ℕ) : ℝ) ^ 2

private theorem small_error_product_bound {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem natural_number_bound_holds : natural_number_bound_condition := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.prime_family_weight_1 := by
    have := W.fil_101.parameter_bounds_1.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.index_2 ≠ 0 := by have := W.fil_101.twenty_le_base; omega
  set t := W.prime_family_weight_1
  set L := t ^ W.index_2
  set η := weight_pairing_of_twisted_conjugacy W.scale
  set lam := ((scale_index_1 W.index_2 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have parameter_pos_1 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := weighted_sum_error_le (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    parameter_pos_1 (by linarith) (by linarith)
  have hmem := evaluation_index_bounds (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    parameter_pos_1 (by linarith) (by linarith)
  have hX := Pri_101.PrimeResidues_6.finite_spectrum_bounds (Λ := W.prime_window_values) parameter_pos_1 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |exists_integral_lift_of_integer W.scale W.prime_window_values - _| ≤ _ at hs
  change exists_integral_lift_of_integer W.scale W.prime_window_values ≤ _ ∧ _ ≤ (1 + η) ^ 2 * exists_integral_lift_of_integer W.scale W.prime_window_values at hX
  set K := exists_integral_lift_of_integer W.scale W.prime_window_values
  set X := Pri_101.finite_spectrum_bound η W.prime_window_values
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have h_le_621 : L ≤ lam := pow_le_majorant
  have h_loc_17053 : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have h_le_7100 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have h_le_2003 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_2003 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (small_error_product_bound parameter_pos_1.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end ExplicitBounds_1
