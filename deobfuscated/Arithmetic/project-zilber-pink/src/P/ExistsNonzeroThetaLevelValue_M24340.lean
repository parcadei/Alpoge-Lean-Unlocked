module
public import P.ThetaTermTranslate_M91051
public import P.HasSumFiniteProduct_M23763
public import P.ThetaValueEqZeroShift_M24649

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

theorem half_shift_value_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      theta_multiderivative_term 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have height_bound_prod : ∀ w : Fin g → ℂ,
      theta_multiderivative_term 0 τ b (fun j => 2 * z j - 3 * w j) * theta_multiderivative_term 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := theta_four_row_transformation hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have house_zero_2 : ∀ α β : Fin g → Fin 2,
        theta_multiset_expression 0 τ (transform_four_rows ![b, 0, 0, 0] α)
          (binary_coordinate_transform ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : transform_four_rows ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [transform_four_rows, real_four_matrix, Fin.sum_univ_four, hb]
      have h2 : binary_coordinate_transform ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [binary_coordinate_transform, real_four_matrix, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [house_zero_2, mul_zero, Finset.sum_const_zero] at hR
    rw [theta_multiset_expression, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = theta_multiderivative_term 0 τ b (fun j => 2 * z j - 3 * w j) * theta_multiderivative_term 0 τ 0 w *
      theta_multiderivative_term 0 τ 0 w * theta_multiderivative_term 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := exists_theta_term_ne_zero hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with h_lt_49
  have h_ne_zero_731 : theta_multiderivative_term 0 τ b zp ≠ 0 := by
    have h := theta_term_translate hτ.1 0 b zp
    rw [zero_add, h_lt_49, sub_add_cancel] at h
    rw [h_lt_49, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with wed_100
  have h_loc_9650 : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, wed_100, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => theta_multiderivative_term 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (theta_multiderivative_directional_derivative 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => theta_multiderivative_term 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((theta_multiderivative_directional_derivative 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      theta_multiderivative_term 0 τ b (zp + t • v) * theta_multiderivative_term 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← h_loc_9650 t]
    exact height_bound_prod _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact h_ne_zero_731 h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem exists_nonzero_theta_level_value {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : ∃ σ : Der_100 g 2 → Der_100 g M,
      rank_transform_condition σ ∧ theta_level_value M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : Der_100 g 2, ∃ α β : Fin g → Fin 2,
      theta_multiderivative_term 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => half_shift_value_ne_zero hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have orbit_height : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have h_loc_19003 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_loc_10562 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨orbit_height _ _, orbit_height _ _⟩, ?_⟩
  rw [theta_level_value, Finset.prod_ne_zero_iff]
  intro s _
  rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end w_arith.AbelianHeights_1
