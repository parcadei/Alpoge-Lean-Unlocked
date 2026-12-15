module
public import P.MeasureParameterBounds_M06398

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace com_125.LogarithmicBallEstimates

theorem polynomial_scale_bound_mono {κ infinite_place_bounds_1 : ℕ} {ω : indexed_polynomial_family_parameter_condition} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : infinite_place_bounds_1 ≤ κ) (h : polynomial_scale_bound κ ω m ℓ S wd 1 q) :
    polynomial_scale_bound infinite_place_bounds_1 ω m ℓ S wd 1 q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => le_trans ?_ (h1 P hP), h2⟩
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le par_101 hw
  have hx : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hκ) (by positivity)

theorem scale_parameter_lower_bounds {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, polynomial_scale_bound κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  have h_loc_20933 : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have hm0 : (0 : ℝ) < m := by linarith
  have h_loc_22687 : (m : ℝ) ^ (40 * κ) ≤ S := hR.bound_refl
  have h_mem_2526 : ∀ j ≤ 40 * κ, (m : ℝ) ^ j ≤ S := fun j hj => le_trans (pow_le_pow_right₀ hm hj) h_loc_22687
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm) h_loc_22687
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (by have := g.inv_sq_pos; positivity)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_loc_306)) hR.finite_sum_log_bound
  have degree_budget : 1 ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound
    exact one_le_mul_of_one_le_of_one_le hβ h_loc_306
  have h_loc_18223 : 1 ≤ wd := le_trans (one_le_mul_of_one_le_of_one_le degree_budget (one_le_pow₀ hm)) hR.half_le_step
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) h_loc_18223
  have hA : ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 := by
    push_cast
    exact hR.generated_subring_le
  have h_ne_zero_861 : 0 ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have h_le_4147 : 0 < (m : ℝ) ^ 12 := by positivity
  have h_le_5148 : 40 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
    have e : (m : ℝ) ^ 13 = m * m ^ 12 := by ring
    rw [e]
    nlinarith
  have h_le_5141 : (m : ℝ) ^ 13 ≤ S := h_mem_2526 13 (by omega)
  have hA2 : ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_ne_zero_861 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_le_7570 : 1 ≤ 200 * ℓ := by linarith [hR.log_bound_3]
  refine ⟨hS1, h_loc_18223, hm, h_le_7570, by nlinarith, ?_, inv_le_one_of_one_le₀ (one_le_pow₀ hm), ?_, ?_, ?_⟩
  · have h_loc_19667 : (8 : ℝ) ≤ (m : ℝ) ^ 24 := le_trans (by linarith) (le_self_pow₀ hm (by norm_num))
    have h_le_6153 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have e : (m : ℝ) ^ 30 = (m : ℝ) ^ 6 * (m : ℝ) ^ 24 := by ring
      have abv_100 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
      rw [e]
      nlinarith
    have hS' : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hR.ultrafilter_scale_of_bounds.1])
    linarith
  · have root_relations : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
    nlinarith
  · intro x hx0 h_loc_22605
    obtain ⟨h_loc_18083, h_le_4474, -, h_loc_21473⟩ := hR.ultrafilter_scale_of_bounds
    have h_le_895 : S ^ 31 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_le_4474
    have h_loc_22808 : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_le_4474
    have integral_extension_eq : 4 ≤ G := by linarith
    have h_le_3931 : 0 ≤ S ^ 31 := by positivity
    calc (x + S ^ 31) ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * G ^ 2 := by ring
      _ ≤ G ^ 3 := by nlinarith [sq_nonneg G]
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ω.Λ := h_loc_21473
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_ne_zero_134 : 0 ≤ ℓ := by linarith [hR.log_bound_3]
    have h_le_3233 : ℓ ≤ m := by
      have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_le_7570 (by omega)
      linarith [hR.log_sum_identity]
    have exh_100 : (m : ℝ) * ℓ ^ 2 ≤ S := by
      have h3 : (m : ℝ) ^ 3 ≤ S := h_mem_2526 3 (by omega)
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 h_le_3233 2
      have e : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
      nlinarith
    refine ⟨h2, Real.log_natCast_nonneg q, le_trans h2 exh_100, fun P hP => ?_⟩
    have hb : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS1
    have h_le_2782 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
    have hlo_102 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
      calc 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
            rw [mul_pow]
            have : (4 : ℝ) ≤ 4 ^ 20 := by norm_num
            nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 20]
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_le_2782 20
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := pow_le_pow_right₀ hb (by omega)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 1 := by positivity
    calc 4 * (P : ℝ) ^ 1 * S ^ 20 = (P : ℝ) ^ 1 * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ 1 * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := mul_le_mul_of_nonneg_left hlo_102 hP0
      _ ≤ q := h1 P hP

theorem parameter_size_estimates {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.log_bound_3
  have h_loc_8110 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_le_3233 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_loc_8110 (by omega)) hR.log_sum_identity
  have h_loc_13737 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.bound_refl
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by
    unfold FiniteSetWithZeroAndFinset.finite_ball_bound
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have hβ : S ^ 31 ≤ g.β := by
    calc S ^ 31 ≤ S ^ κ := pow_le_pow_right₀ hS1 hκ
      _ ≤ (S * g.finite_ball_bound L) ^ κ := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) h_loc_306
      _ ≤ g.β := hR.finite_sum_log_bound
  have h_le_3931 : 1 ≤ S ^ 31 := one_le_pow₀ hS1
  have degree_budget : S ^ 31 ≤ g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound
    exact le_trans hβ (le_mul_of_one_le_right g.beta_condition.le h_loc_306)
  have ten_101 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
  have h_loc_18223 : S ^ 31 * (m : ℝ) ^ (40 * κ + 2) ≤ wd :=
    le_trans (mul_le_mul_of_nonneg_right degree_budget (by positivity)) hR.half_le_step
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have hwa : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_loc_20383 par_101
  refine ⟨hm, by linarith, h_le_3233, h_loc_8110, ?_, ?_, ?_, hR.fourth_pow_le_power, ?_, g.inv_sq_pos, hR.scale_eq_4, ?_, hS1⟩
  · rw [h_loc_13737]; exact hR.le_auxiliary_bound
  · rw [h_loc_13737]; exact hR.generated_subring_le
  · calc (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
      _ ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_left (by positivity) h_le_3931
      _ ≤ wd := h_loc_18223
      _ ≤ _ := hwa
  · calc S ^ 31 ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_right (by positivity) ten_101
      _ ≤ wd := h_loc_18223
      _ ≤ _ := hwa
  · exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hR.bound_refl

theorem small_parameter_power_estimate {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (h_le_8763 : m ^ 6 ≤ A) (h_arg_6005 : A ≤ 2 * m ^ 6)
    (hlt_103 : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (h_ne_zero_134 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm0 : 0 ≤ m := by linarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) h_le_8763
  have h_ne_zero_861 : 0 ≤ A := by linarith
  have h_le_1907 : 0 ≤ m ^ 4 := by positivity
  have h_le_83 : 6 * m ^ 4 ≤ A := by
    have par_101 : 6 ≤ m ^ 2 := by nlinarith
    calc 6 * m ^ 4 ≤ m ^ 2 * m ^ 4 := by nlinarith
      _ = m ^ 6 := by ring
      _ ≤ A := h_le_8763
  have t1 : 2 * A * m ^ 4 ≤ A ^ 2 / 3 := by nlinarith [mul_le_mul_of_nonneg_left h_le_83 h_ne_zero_861]
  have h_loc_21707 : 12 ≤ m ^ 36 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_mem_1331 : η * m ^ 4 * 12 ≤ 1 := by
    have h1 : η * m ^ 4 * 12 ≤ η * m ^ 4 * m ^ 36 := mul_le_mul_of_nonneg_left h_loc_21707 (by positivity)
    have h2 : η * m ^ 4 * m ^ 36 = η * m ^ 40 := by ring
    linarith
  have t2 : 4 * A ^ 2 * η * m ^ 4 ≤ A ^ 2 / 3 := by
    have hA2 : 0 ≤ A ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_mem_1331 hA2]
  have hsum : A * c + s + e ≤ 3 * (A * c) := by
    have : c ≤ A * c := le_mul_of_one_le_left hc0 hA1
    linarith
  have h_le_3233 : ℓ * m ^ 4 ≤ m ^ 5 := by
    calc ℓ * m ^ 4 ≤ m * m ^ 4 := mul_le_mul_of_nonneg_right hℓ h_le_1907
      _ = m ^ 5 := by ring
  have complex_derivative_eq : A ^ 3 ≤ 8 * m ^ 18 := by
    calc A ^ 3 ≤ (2 * m ^ 6) ^ 3 := pow_le_pow_left₀ h_ne_zero_861 h_arg_6005 3
      _ = 8 * m ^ 18 := by ring
  have h_le_2842 : 10 ^ 6 ≤ m ^ 7 := le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have commute_adjoin_of_commute_pow : c * m ^ 23 * 10 ^ 6 ≤ 1 := by
    have h1 : c * m ^ 23 * 10 ^ 6 ≤ c * m ^ 23 * m ^ 7 := mul_le_mul_of_nonneg_left h_le_2842 (by positivity)
    have h2 : c * m ^ 23 * m ^ 7 = c * m ^ 30 := by ring
    linarith
  have hlo_102 : A ^ 3 * c * m ^ 5 ≤ 8 * (c * m ^ 23) := by
    calc A ^ 3 * c * m ^ 5 ≤ 8 * m ^ 18 * c * m ^ 5 := by gcongr
      _ = 8 * (c * m ^ 23) := by ring
  have matrix_submodule_bound_combined : 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 ≤ A ^ 2 / 3 := by
    have matrix_differential_eq : 0 ≤ 10 ^ 4 * (A * A) ^ 2 := by positivity
    have h_le_6806 : 0 ≤ ℓ * m ^ 4 := by positivity
    calc 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4
        = 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * (ℓ * m ^ 4) := by ring
      _ ≤ 10 ^ 4 * (A * A) ^ 2 * (3 * (A * c)) * m ^ 5 := by gcongr
      _ = 3 * 10 ^ 4 * A ^ 2 * (A ^ 3 * c * m ^ 5) := by ring
      _ ≤ 3 * 10 ^ 4 * A ^ 2 * (8 * (c * m ^ 23)) := by gcongr
      _ ≤ A ^ 2 / 3 := by nlinarith [sq_nonneg A]
  have e1 : (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 =
      2 * A * m ^ 4 + 4 * A ^ 2 * η * m ^ 4 + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 := by ring
  rw [e1]
  linarith

theorem dyadic_upper_scale_bound {κ infinite_place_bounds_1 : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_ne_zero_697 : infinite_place_bounds_1 ≤ κ) {U : ℝ} (h_loc_10578 : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1 ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1) ≤ G := by
  obtain ⟨hm, h_ne_zero_134, h_le_3233, h_loc_8110, h_le_8763, h_arg_6005, h_le_7462, hG, -, -, -, -, -⟩ := parameter_size_estimates hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have h_ne_zero_861 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_le_7462
  have analytic_geometry : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_bounds_1 := by positivity
  have hC : (200 * ℓ) ^ infinite_place_bounds_1 ≤ (m : ℝ) := le_trans (pow_le_pow_right₀ h_loc_8110 h_ne_zero_697) hR.log_sum_identity
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp g.η ≤ 3 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans g.scale_eq_4 (by norm_num))
    have h2 := Real.exp_one_lt_d9
    linarith
  have hU' : U ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
    calc U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := hU
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * 3) := by gcongr
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
          apply mul_le_mul_of_nonneg_left _ h_ne_zero_861
          nlinarith
  have h_le_4752 : ℓ ≤ (m : ℝ) := by linarith
  have h_le_7047 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 h_le_4752 2
    nlinarith
  have h_le_5656 : (0 : ℝ) ≤ (m : ℝ) * ℓ ^ 2 := by positivity
  refine ⟨add_nonneg (mul_nonneg h_le_5656 (by linarith)) (mul_nonneg (mul_nonneg h_ne_zero_861 (by linarith)) analytic_geometry), ?_⟩
  have h_loc_18478 : ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul h_arg_6005 h_arg_6005 h_ne_zero_861 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_loc_102 : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h13 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_lt_190 : (m : ℝ) ^ 15 ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := by
    calc (m : ℝ) ^ 15 = ((m : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := pow_le_pow_left₀ (by positivity) h_le_7462 3
  have combine_arithmetic_bounds : (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) ≤
      (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) + 2 * ((m : ℝ) ^ 2 * wd)) :=
    mul_le_mul h_le_7047 (by linarith) (by linarith) (by positivity)
  have h_le_1708 : ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1 ≤
      ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinite_place_bounds_1)
      ≤ ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) +
          2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ)) := by
        gcongr
    _ = 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * ((2 ^ h : ℕ) : ℝ) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (4 * (m : ℝ) ^ 12) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 6) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (4 * (m : ℝ) ^ 12) := by gcongr
    _ = 16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) + 4 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 9) +
          16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 13) := by ring
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) := by
        have field_condition_of_matrix_valuation := mul_le_mul_of_nonneg_left h_loc_102 ha0
        have h_loc_12645 := mul_le_mul_of_nonneg_left h13 ha0
        linarith
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3) := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have : 0 ≤ ((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3 := by positivity
        nlinarith
    _ ≤ G := hG

theorem dyadic_scale_product_bound {κ infinite_place_bounds_1 : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_ne_zero_697 : infinite_place_bounds_1 ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_bounds_1)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  obtain ⟨hm, h_ne_zero_134, h_le_3233, h_loc_8110, h_le_8763, -, h_le_7462, -, h_lt_1192, -, -, -, -⟩ := parameter_size_estimates hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_le_7462
  have hA1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := le_trans (one_le_pow₀ hm1) h_le_8763
  have h_ne_zero_861 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have h_le_4752 : ℓ ≤ (m : ℝ) := by linarith
  have h_le_7047 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 h_le_4752 2
    nlinarith
  have h3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_loc_20933 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    calc 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by nlinarith
      _ = (m : ℝ) ^ 6 := by ring
  have h_loc_15793 : (m : ℝ) * ℓ ^ 2 * 2 ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have integral_finset : (1 : ℝ) ≤ (200 * ℓ) ^ infinite_place_bounds_1 := one_le_pow₀ h_loc_8110
  have hX : (200 * ℓ) ^ infinite_place_bounds_1 * (200 * ℓ) ≤ (200 * ℓ) ^ (κ + 3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h_loc_8110 (by omega)
  have h_loc_7209 : 2 + 4 * (200 * ℓ) ^ infinite_place_bounds_1 ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    have h_le_6806 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hR.log_bound_3]
    have := mul_le_mul_of_nonneg_left h_le_6806 (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_bounds_1)
    linarith
  have h_loc_18478 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by nlinarith
  have h_loc_3736 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by positivity
  have t1 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right h_loc_15793 ha0
    have e : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) =
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * 2 * ((m : ℝ) ^ 2 * wd)) := by ring
    rw [e, mul_assoc (((2 ^ h : ℕ) : ℝ)) (((2 ^ h : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left this h_ne_zero_861
  have t2 : ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinite_place_bounds_1)) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ infinite_place_bounds_1) := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ infinite_place_bounds_1)
    have h_loc_16805 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this h_loc_16805
    nlinarith
  have matrix_submodule_bound_combined : S ^ 31 ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) :=
    le_trans h_lt_1192 (le_mul_of_one_le_left ha0 h_loc_18478)
  have hfin := mul_le_mul_of_nonneg_left h_loc_7209 h_loc_3736
  nlinarith

theorem sqrt_dyadic_error_bound {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  obtain ⟨hm, h_ne_zero_134, h_le_3233, -, h_le_8763, h_arg_6005, -, -, -, hlt_103, hη, h_loc_23704, hS1⟩ := parameter_size_estimates hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_ne_zero_861 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul_self h_ne_zero_861]
  have hlo_118 : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq hlo_118]
  apply Real.sqrt_le_sqrt
  have h_le_2852 : (0 : ℝ) < (m : ℝ) ^ 30 := by positivity
  have h_loc_16733 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hc : ((m : ℝ) ^ 30)⁻¹ * (m : ℝ) ^ 30 = 1 := inv_mul_cancel₀ h_le_2852.ne'
  have h_mem_1331 : g.η * (m : ℝ) ^ 40 ≤ 1 := by
    calc g.η * (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 40)⁻¹ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hη h_loc_16733.le
      _ = 1 := inv_mul_cancel₀ h_loc_16733.ne'
  have hs : 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [one_div]; exact inv_anti₀ h_le_2852 h_loc_23704
  have h_loc_9143 := small_parameter_power_estimate hm h_le_8763 h_arg_6005 hlt_103.le h_mem_1331 (by positivity) hc hs he₁ h_ne_zero_134
    (by linarith)
  have h_le_1907 : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hsq : (((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ)) ^ 2 = ((2 ^ h : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    field_simp
  rw [hsq, le_div_iff₀ h_le_1907]
  exact h_loc_9143

end com_125.LogarithmicBallEstimates
