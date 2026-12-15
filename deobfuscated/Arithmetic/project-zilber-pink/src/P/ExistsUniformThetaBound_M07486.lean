module
public import P.NormWeightedDegreeLe_M13715
public import P.ThetaValueEqZeroShift_M24649

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem theta_value_eq_multiderivative (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    theta_value_at_level M τ c = theta_multiderivative_term 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  rw [theta_value_at_level, theta_value_eq_zero_shift, theta_partial_derivative]
  congr 1
  funext j
  simp

private theorem quarter_le_abs_shift_of_remainder {M' x : ℕ} (hM' : 0 < M') (hx : x % (2 * M') = M') (n : ℤ) :
    1 / 4 ≤ |(n : ℝ) + (x : ℝ) / ((4 * M' : ℕ) : ℝ)| := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * M' * q + M' :=
    ⟨x / (2 * M'), by have := Nat.div_add_mod x (2 * M'); omega⟩
  have hM : (0 : ℝ) < M' := by exact_mod_cast hM'
  have key : (n : ℝ) + ((2 * M' * q + M' : ℕ) : ℝ) / ((4 * M' : ℕ) : ℝ) =
      ((4 * n + 2 * q + 1 : ℤ) : ℝ) / 4 := by
    push_cast
    field_simp
    ring
  have h1 : (1 : ℤ) ≤ |4 * n + 2 * (q : ℤ) + 1| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((4 * n + 2 * q + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem exists_uniform_theta_bound_1 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), period_matrix_bound_1 c τ → ‖theta_value_at_level M τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := theta_multiderivative_term_norm_bound (0 : Multiset (Fin g)) hc
  refine ⟨max C 0, fun M τ hτ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun x => ?_⟩
  rw [theta_value_eq_multiderivative]
  exact (hC τ hτ _ _).trans (le_max_left _ _)

theorem theta_level_exponential_decay (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
      ∀ σ : Der_100 g 2 → Der_100 g M, rank_transform_condition σ →
        ‖theta_level_value M τ σ‖ ≤ C * Real.exp (-c' * period_matrix_bound τ) := by
  obtain ⟨C₀, hC₀⟩ := exists_uniform_theta_bound_1 g hc
  obtain ⟨C₁, c', hc', hC₁⟩ := theta_term_gaussian_decay g hc
  set K := max C₀ 1
  refine ⟨C₁ * K ^ Fintype.card (Der_100 g 2), c', hc', fun M hM height_ratio_le τ hτ σ hσ => ?_⟩
  obtain ⟨M', rfl⟩ := height_ratio_le
  have hM' : 0 < M' := by omega
  set s₀ : Der_100 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖theta_value_at_level (4 * M') τ (σ s₀)‖ ≤ C₁ * Real.exp (-c' * period_matrix_bound τ) := by
    rw [theta_value_eq_multiderivative]
    refine hC₁ τ hτ _ _ fun j n => ?_
    have h := (hσ s₀ j).1
    rw [show ((s₀.1 j : Fin 2) : ℕ) = 1 from rfl, show 4 * M' / 2 = 2 * M' by omega,
      show 4 * M' / 4 = M' by omega, one_mul] at h
    exact quarter_le_abs_shift_of_remainder hM' h n
  have h₁ : ∀ s, ‖theta_value_at_level (4 * M') τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (theta_value_at_level (4 * M') τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_mem_588 : ∏ s ∈ Finset.univ.erase s₀, ‖theta_value_at_level (4 * M') τ (σ s)‖ ≤
      K ^ Fintype.card (Der_100 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (Der_100 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [theta_level_value, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ C₁ * Real.exp (-c' * period_matrix_bound τ) * K ^ Fintype.card (Der_100 g 2) :=
        mul_le_mul h₀ h_mem_588 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

end w_arith.AbelianHeights_1
