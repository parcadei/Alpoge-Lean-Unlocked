module
public import P.MeasureParameterBounds_M06398
public import P.FiniteBallScaleParameters_M17391

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125

theorem polynomial_scale_bound.mono {κ κ' : ℕ} {ω : indexed_polynomial_family_parameter_condition} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : polynomial_scale_bound κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    polynomial_scale_bound κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace MeasureParameterBounds
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem million_le_measure_size (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem ball_scale_bound_pos (g : FiniteSetWithZeroAndFinset) (L : ℕ) : 0 < g.ball_scale_bound L :=
  mul_pos g.beta_condition (Real.exp_pos _)

theorem one_le_measure_scale (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.bound_refl

theorem one_le_measure_parameter (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.one_le_measure_scale) hR.scale_pow_le_current_index_1

theorem eight_mul_ball_scale_le (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : 8 * g.ball_scale_bound L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := ball_scale_bound_pos g L
  have h_loc_9582 : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.half_le_step]

theorem window_width_pos (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.eight_mul_ball_scale_le; have := ball_scale_bound_pos g L; linarith

theorem ball_scale_mul_le (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : 8 * g.ball_scale_bound L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.eight_mul_ball_scale_le; have := hR.window_width_pos
  nlinarith

theorem eight_mul_width_le_sq_mul_width (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.window_width_pos
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end MeasureParameterBounds

theorem exp_eta_le (g : FiniteSetWithZeroAndFinset) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.inv_sq_pos (by linarith [g.scale_eq_4])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.scale_eq_4]) (by norm_num)]; linarith [g.scale_eq_4]
  linarith

theorem finite_fiber_sum {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace MeasureParameterBounds
variable {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem exponential_scale_ratio_le (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.window_width_pos
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := exp_eta_le g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem exponential_scale_window (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {iA is_term_binary_apply : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (is_term_binary_apply α * g.η) ∧
      g.β * Real.exp (is_term_binary_apply α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    FiniteBallScaleParameters g L m (2 ^ h) k wd (fun α => g.β * Real.exp (is_term_binary_apply α * g.η) / ((m : ℝ) ^ 2 * wd)) iA is_term_binary_apply where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  cartan_matrix_a_pos_def := Nat.one_le_two_pow
  index_le_bound := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.le_auxiliary_bound
    exact_mod_cast this
  length_pos_1 := hR.length_pos_1
  order_mul_eta_le_one := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.scale_eq_4 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.one_le_measure_parameter; exact_mod_cast this
  coordinate_weight_pos_1 := hR.window_width_pos
  mem_iff_sub_const_bounded := fun α hα => hR.exponential_scale_ratio_le (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.ball_scale_mul_le
    have hj := ball_scale_bound_pos g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.ball_scale_bound L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.beta_condition.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.inv_sq_pos.le
    exact_mod_cast h4.le
  inv_double_le_measure_ratio := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, rea_104⟩ := hR.exponential_scale_ratio_le h1 h2
    have h_loc_18223 := hR.window_width_pos
    have hk := hR.one_le_measure_parameter
    have hj := ball_scale_bound_pos g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.log_size_condition
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.window_width_pos
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  mul_lower_le_error := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.ball_scale_mul_le
    have hj := ball_scale_bound_pos g L
    linarith


theorem beta_le_ball_scale_third (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.ball_scale_bound L / 3 := by
  have hk := hR.one_le_measure_parameter
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have global_bound_of_local_estimates_1 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have h_loc_306 : 3 ≤ g.finite_ball_bound L := by have := hR.logarithmic_bound_2; nlinarith
  show g.β ≤ g.β * g.finite_ball_bound L / 3
  have := g.beta_condition
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem one_le_scaled_sq_width (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.one_le_measure_scale
  have hk := hR.one_le_measure_parameter
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have global_bound_of_local_estimates_1 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk par_101
  have h_loc_306 : 1 ≤ g.finite_ball_bound L := by have := hR.logarithmic_bound_2; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS h_loc_306)) hR.finite_sum_log_bound
  have hj : 1 ≤ g.ball_scale_bound L := one_le_mul_of_one_le_of_one_le hβ h_loc_306
  have h_loc_18223 := hR.eight_mul_ball_scale_le
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le par_101 (by linarith)
  nlinarith

theorem log_size_le_scale_pow (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.bound_refl
    rw [Real.log_pow] at this; linarith [hR.log_estimate_5]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.kappa_bound; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.log_bound_3
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem dyadic_square_le_scale_cube (hR : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.generated_subring_le
  have hS := hR.one_le_measure_scale
  have h_ne_zero_861 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA h_ne_zero_861 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.kappa_bound; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.bound_refl)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end MeasureParameterBounds

theorem scaled_pow_le_pow {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (hlo_156 : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end com_125
