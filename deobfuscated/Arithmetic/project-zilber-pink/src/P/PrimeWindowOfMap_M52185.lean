import P.PolynomialConditionOfArithmeticAction_M06586
import P.EventuallyAndOfFieldExtensions_M32523
import P.ExistsAdmissibleRepresentativeMod_M14982

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open w_arith.AbelianHeights_1 Matrix Complex SiegelGeometry

theorem norm_eq_shifted_matrix_norm {g M : ℕ} (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (c : FiniteRelationWitnesses g M) : ‖exi_113 M τ y c‖ =
    ‖theta_multiderivative_term 0 τ (fun j => -(((c (.inr j) : ℕ) : ℝ) / M + y (.inr j)))
      fun j => ((((c (.inl j) : ℕ) : ℝ) / M + y (.inl j) : ℝ) : ℂ)‖ := by
  rw [exi_113, norm_weight_eq_norm_sum, complex_transform_eq_cast, theta_multiderivative_translation, norm_mul, add_zero, automorphy_bound_of_finite_cosets]
  have : ∀ x : power_series_order_ideal g → ℝ, (is_term_grouped_coefficients x ⬝ᵥ box_divisibility_of_separation x / 2).im = 0 := fun x => by simp [box_divisibility_of_separation, is_term_grouped_coefficients, dotProduct, im_sum]
  rw [this, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rfl

theorem polynomial_identity_of_valuation_bound : polynomial_identity_condition_5 := by
  intro g c hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨D, hD, h_loc_1476⟩ : ∃ D : ℕ, 0 < D ∧ 1 / (D : ℝ) ≤ c := ⟨n + 1, n.succ_pos, by push_cast; exact hn.le⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C₀, hC₀⟩ := theta_multiderivative_term_norm_bound (g := g) 0 hc
  refine ⟨1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2, by positivity, fun M hM hd => ?_⟩
  have hR := matrix_bound_of_explicit_estimate (g := g) hD (Nat.le_of_dvd hM hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine ⟨max C₀ (Real.pi * (g * D) + 1), lt_max_of_lt_right (by positivity), fun τ ⟨hτ, r1, r2, add_le_mul_add_div, _⟩ y => ⟨?_, ?_⟩⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have h_loc_2373 : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right h_loc_1476 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => SchemeSetting_1.exists_admissible_representative_mod hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right h_loc_1476
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (add_le_mul_add_div x), fun j => h_loc_1476.trans (r1 j), h_loc_2373⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖theta_derivative_term_1 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖exi_113 M τ y‖ := by
      rw [theta_fourier_average 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖exi_113 M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (exi_113 M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : FiniteRelationWitnesses g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := norm_ex_1 (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [norm_eq_shifted_matrix_norm, e1, theta_multiderivative_term_periodic, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖theta_series_lattice_term τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [theta_series_lattice_term, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * witt_lift_scale τ := by
      rw [witt_lift_scale, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := h_loc_2373 i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ witt_lift_scale τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have h5 := le_max_right C₀ (Real.pi * (g * D) + 1)
    generalize max C₀ (Real.pi * (g * D) + 1) = C at h5 ⊢
    have abv_100 : Real.exp (-(C * (1 + witt_lift_scale τ))) ≤ ‖theta_series_lattice_term τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (theta_series_lattice_term τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun k => ?_
    rw [norm_eq_shifted_matrix_norm]
    exact (hC₀ τ ⟨hτ, add_le_mul_add_div, r1, r2⟩ _ _).trans (le_max_left _ _)

theorem prime_window_of_map (hB : absolute_value_hypothesis) (hR : valuation_reduction_principle) (hA : uniform_lie_comparison) (h7 : LieComparisonWitness) (hG : unlikely_intersection_height_bound_2) (hL : polynomial_identity_condition_5) : analytic_number_field_condition_1 := by
  intro g
  obtain ⟨c, hc, h_loc_10644⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_mem_2089⟩ := hA g c hc
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (hB g c' h1) (ThresholdIndexedPath.eve_100 (hL g c' h1) (hG g))) fun M hM ⟨⟨h4, 𝒯, hb⟩, hl, hg⟩ => ?_
  exact ⟨c', 𝒯, ⟨hM, h4, c, c', η, h1, h2, h3, h_loc_10644, h_mem_2089, hb⟩,
    ⟨h1, fun τ hτ => (h_loc_10644 τ hτ).imp fun γ h => (h7 g).2.1 c c' _ h1 h2 h⟩, hb, hl, hg⟩

end is_admissible_matrix.B
