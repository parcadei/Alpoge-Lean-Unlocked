module
public import P.NormThetaTermAtZero_M62836
public import P.ThetaFourierAverage_M18663
public import P.Value_M06289
import P.ThetaValueEqZeroShift_M24649
public import P.DistLeOfApproximatesLinear_M35967
import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

theorem exists_theta_value_norm_ge_half_1 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : uniform_parameter_and_period_bounds g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ → ∃ a : Der_100 g M, 1 / 2 ≤ ‖theta_value_at_level M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / matrix_size_bound_5 g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_matrix_size_bound g)
  have hC : uniform_parameter_bound g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have h_ne_zero_1249 : theta_series_lattice_term τ 0 (0 : Fin g → ℝ) = 1 := by simp [theta_series_lattice_term]
  have hw0 : weighted_degree_1 0 (0 : Fin g → ℝ) = 1 := by simp [weighted_degree_1]
  rw [hu, h_ne_zero_1249, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have commute_adjoin_of_commute_pow : 1 / 2 ≤ ‖theta_derivative_term_1 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (theta_derivative_term_1 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, nonvanishing_on_closed_ball_of_frequently⟩ := theta_eq_linear_combination hM (0 : Fin g → ℤ)
  have hsum := nonvanishing_on_closed_ball_of_frequently 0 τ hτ.1 0
  rw [hu] at hsum
  have h_loc_9611 : ∀ c, theta_partial_derivative 0 M τ 0 c = theta_value_at_level M τ c := fun c => by
    rw [theta_value_at_level]
    exact (theta_value_eq_zero_shift M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖theta_value_at_level M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖theta_derivative_term_1 0 M τ 0 0‖ := commute_adjoin_of_commute_pow
    _ = ‖∑ c, l c * theta_value_at_level M τ c‖ := by simp only [hsum, h_loc_9611]
    _ ≤ ∑ c, ‖l c‖ * ‖theta_value_at_level M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖theta_value_at_level M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖theta_value_at_level M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖theta_value_at_level M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖theta_value_at_level M τ c₀‖ := one_mul _

theorem exists_theta_norm_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∃ a : Der_100 g M, c₀ ≤ ‖theta_value_at_level M τ a‖ := by
  obtain ⟨M₀, h_loc_3537⟩ := eventually_matrix_finset_condition g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM first_period_eq =>
    exists_theta_value_norm_ge_half_1 first_period_eq (h_loc_3537 M hM)⟩

end w_arith.AbelianHeights_1
