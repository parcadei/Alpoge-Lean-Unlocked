module
public import P.ThetaPartialDerivative_M40513

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

def frame_dimension_bound (g : ℕ) : ℕ := g * (g + 1) / 2

def genus_matrix_size (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def matrix_size_bound_5 (g : ℕ) : ℕ := 2 * (frame_dimension_bound g + 1).factorial * (frame_dimension_bound g + 1) * 2 ^ (frame_dimension_bound g + 1)

def matrix_degree_bound (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * matrix_size_bound_5 g

def dual_ideal_norm_bound (g : ℕ) : ℕ := 2 * matrix_degree_bound g (genus_matrix_size g)

def uniform_parameter_bound (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖theta_derivative_term_1 s M τ (fun j => (v j : ℝ) / M) 0 -
          weighted_degree_1 s (fun j => (v j : ℝ) / M) * theta_series_lattice_term τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖theta_series_lattice_term τ 0 fun j => (v j : ℝ) / M‖

def period_size_condition (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, period_matrix_bound_1 c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖theta_series_lattice_term τ 0 u‖ / 2 ≤ ‖theta_derivative_term_1 0 M τ u fun j => (b j : ℂ)‖

def uniform_parameter_and_period_bounds (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, uniform_parameter_bound g' c (1 / matrix_size_bound_5 g') M ∧ period_size_condition g' c M

theorem period_matrix_bound_1.dist_le_of_approximates_linear {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : period_matrix_bound_1 c τ) :
    period_matrix_bound_1 c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem uniform_parameter_bound.mono {g M : ℕ} {c δ δ' : ℝ} (h : uniform_parameter_bound g c δ M) (hδ : δ ≤ δ') :
    uniform_parameter_bound g c δ' M := by
  intro τ hτ v wed_100 s hs
  refine (h τ hτ v wed_100 s hs).trans ?_
  gcongr

theorem uniform_parameter_and_period_bounds.mono {g g' M : ℕ} {c c' : ℝ} (h : uniform_parameter_and_period_bounds g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    uniform_parameter_and_period_bounds g' c' M := by
  intro g'' h_loc_24954
  obtain ⟨h₁, h₂⟩ := h g'' (h_loc_24954.trans hg)
  exact ⟨fun τ hτ => h₁ τ (period_matrix_bound_1.dist_le_of_approximates_linear hc hτ), fun τ hτ => h₂ τ (period_matrix_bound_1.dist_le_of_approximates_linear hc hτ)⟩

theorem two_le_matrix_size_bound (g : ℕ) : 2 ≤ matrix_size_bound_5 g := by
  unfold matrix_size_bound_5
  have h₁ := (frame_dimension_bound g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (frame_dimension_bound g + 1) := by positivity
  have h₃ : 0 < frame_dimension_bound g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem card_optional_triangular_indices (g : ℕ) : Fintype.card (Option (upper_triangular_indices g)) = frame_dimension_bound g + 1 := by
  rw [Fintype.card_option, frame_dimension_bound, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem genus_matrix_size_pos (g : ℕ) : 0 < genus_matrix_size g := by
  unfold genus_matrix_size
  positivity

theorem genus_matrix_size_mono {g g' : ℕ} (h : g' ≤ g) : genus_matrix_size g' ≤ genus_matrix_size g := by
  unfold genus_matrix_size
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem matrix_size_bound_mono {g g' : ℕ} (h : g' ≤ g) : matrix_size_bound_5 g' ≤ matrix_size_bound_5 g := by
  have hs : frame_dimension_bound g' + 1 ≤ frame_dimension_bound g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold matrix_size_bound_5
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end w_arith.AbelianHeights_1
