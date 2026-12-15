module
public import P.MultivariatePolynomialCondition_M84517

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private def theta_summand_real_shift (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

private def shifted_theta_series (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, theta_summand_real_shift τ ((fun j => (n j : ℂ)) + α) w

private lemma theta_characteristic_shift_1 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Der_100 g M) :
    the_102 M τ z c = shifted_theta_series τ (fun j => ((c.1 j : ℕ) : ℂ) / M)
      (z + fun j => ((c.2 j : ℕ) : ℂ) / M) := rfl

private lemma dot_mul_vec_comm_of_symmetric {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P : Fin g → ℂ) : P ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ P := by
  rw [dotProduct_mulVec, dotProduct_comm (P ᵥ* τ), ← mulVec_transpose, hτ.eq]

private lemma theta_characteristic_shift {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α P w : Fin g → ℂ) :
    shifted_theta_series τ (α + P) w =
      exp (Real.pi * I * (P ⬝ᵥ τ *ᵥ P) + 2 * Real.pi * I * (P ⬝ᵥ w)) *
        shifted_theta_series τ α (w + τ *ᵥ P) := by
  unfold shifted_theta_series
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← add_assoc]
  unfold theta_summand_real_shift
  rw [← exp_add]
  congr 1
  generalize (fun j => (n j : ℂ)) + α = u
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [dot_mul_vec_comm_of_symmetric hτ u P]
  ring

private lemma theta_characteristic_integer_period (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (k : Fin g → ℤ) :
    shifted_theta_series τ (α + fun j => (k j : ℂ)) w = shifted_theta_series τ α w := by
  unfold shifted_theta_series
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq _)
  congr 1
  funext n
  refine congrArg (fun u => theta_summand_real_shift τ u w) ?_
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

private lemma theta_argument_integer_shift (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (l : Fin g → ℤ) :
    shifted_theta_series τ α (w + fun j => (l j : ℂ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ))) * shifted_theta_series τ α w := by
  unfold shifted_theta_series
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold theta_summand_real_shift
  have hn : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((n ⬝ᵥ l : ℤ) : ℂ) := by
    simp [dotProduct]
  have hu : ((fun j => (n j : ℂ)) + α) ⬝ᵥ (fun j => (l j : ℂ)) =
      ((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ) := by
    rw [add_dotProduct, hn]
  rw [dotProduct_add, hu, ← exp_add]
  have key : Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
        2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w +
          (((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ))) =
      (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ)) +
        (Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
          2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w))) +
        ((n ⬝ᵥ l : ℤ) : ℂ) * (2 * Real.pi * I) := by
    ring
  rw [key, exp_add _ ((n ⬝ᵥ l : ℤ) * (2 * Real.pi * I)), exp_int_mul_two_pi_mul_I, mul_one]

private lemma cast_mod_div_eq {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (a x : ℕ) :
    (((a + K * x) % (N * K) : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) =
      (a : ℂ) / ((N * K : ℕ) : ℂ) + (x : ℂ) / N +
        (((-(((a + K * x) / (N * K) : ℕ) : ℤ)) : ℤ) : ℂ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  generalize (a + K * x) / (N * K) = q at h ⊢
  have hc : (((a + K * x) % (N * K) : ℕ) : ℂ) = a + K * x - (N * K : ℂ) * (q : ℂ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [hc, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  field_simp
  ring

private lemma dvd_sub_mod_mul (N K a x : ℕ) :
    (K : ℤ) ∣ (a : ℤ) - (((a + K * x) % (N * K) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  refine ⟨N * (((a + K * x) / (N * K) : ℕ) : ℤ) - x, ?_⟩
  have h' : (((a + K * x) % (N * K) : ℕ) : ℤ) +
      N * K * (((a + K * x) / (N * K) : ℕ) : ℤ) = a + K * x := by
    exact_mod_cast h
  linear_combination -h'

private def combine_rank_indices (N K : ℕ) (analytic_extension_condition_14 : 0 < N * K) (c : Der_100 g (N * K))
    (d : Der_100 g N) : Der_100 g (N * K) :=
  (fun j => ⟨((c.1 j : ℕ) + K * (d.1 j : ℕ)) % (N * K), Nat.mod_lt _ analytic_extension_condition_14⟩,
    fun j => ⟨((c.2 j : ℕ) + K * (d.2 j : ℕ)) % (N * K), Nat.mod_lt _ analytic_extension_condition_14⟩)

private lemma chart_compatible_level_lift {N K : ℕ} (hN : 0 < N) (analytic_extension_condition_14 : 0 < N * K)
    (c : Der_100 g (N * K)) (d : Der_100 g N) :
    chart_compatible (N * K) N c (combine_rank_indices N K analytic_extension_condition_14 c d) := by
  intro j
  rw [Nat.mul_div_cancel_left K hN]
  exact ⟨dvd_sub_mod_mul N K _ _, dvd_sub_mod_mul N K _ _⟩

private lemma theta_value_at_lifted_characteristic {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (c : Der_100 g (N * K))
    (d : Der_100 g N)
    (hd : the_102 N τ (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) d ≠ 0) :
    theta_value_at_level (N * K) τ (combine_rank_indices N K (Nat.mul_pos hN hK) c d) ≠ 0 := by
  set P : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hP
  set Q : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hQ
  set D : Fin g → ℂ := fun j => ((d.1 j : ℕ) : ℂ) / N with hD
  set E : Fin g → ℂ := fun j => ((d.2 j : ℕ) : ℂ) / N with hE
  set c' := combine_rank_indices N K (Nat.mul_pos hN hK) c d with hc'
  obtain ⟨k, hk⟩ : ∃ k : Fin g → ℤ,
      (fun j => ((c'.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = P + D + fun j => (k j : ℂ) :=
    ⟨fun j => -(((c.1 j + K * d.1 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact cast_mod_div_eq hN hK _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin g → ℤ,
      (fun j => ((c'.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = Q + E + fun j => (l j : ℂ) :=
    ⟨fun j => -(((c.2 j + K * d.2 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact cast_mod_div_eq hN hK _ _⟩
  rw [theta_characteristic_shift_1] at hd
  rw [theta_value_at_level, theta_characteristic_shift_1, zero_add, hk, hl, theta_characteristic_integer_period,
    theta_argument_integer_shift, add_comm P D, theta_characteristic_shift hτ,
    show Q + E + τ *ᵥ P = τ *ᵥ P + Q + E by abel]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hd)

theorem complex_matrix_polynomial_property : theta_nonvanishing_of_differentiability := by
  intro weierstrass_root_parameters g M τ c hM h_ne_209 hτ
  obtain ⟨K, rfl⟩ := h_ne_209
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (weierstrass_root_parameters g 2 τ
    (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((2 * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((2 * K : ℕ) : ℂ)) two_pos (dvd_refl 2) hτ)
  refine ⟨combine_rank_indices 2 K (Nat.mul_pos two_pos hK0) c d, chart_compatible_level_lift two_pos _ c d,
    theta_value_at_lifted_characteristic two_pos hK0 hτ.1 c d ?_⟩
  simpa only [theta_coordinates, Pi.zero_apply] using hd

end w_arith.AbelianHeights_1
