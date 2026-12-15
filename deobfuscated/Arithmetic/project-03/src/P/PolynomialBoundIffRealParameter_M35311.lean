module
public import P.CoprimeCubicExample_M65598

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def degree_dimension_condition (n d : ℕ) (κ : ℝ) : Prop := degree_growth_condition_with_real_parameter n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def admissible_complexity_condition (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_form_size_condition n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def admissible_bound_condition (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_polynomial_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def admissible_polynomial_bound_1 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_form_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def exists_computable_admissible_complexity : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ admissible_complexity_condition degree_dimension_condition fun n d t => C (n, d, t)

def polynomial_dimension_condition_2 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ admissible_bound_condition degree_dimension_condition fun n d t => C (n, d, t)

def polynomial_degree_condition_54 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ admissible_polynomial_bound_1 degree_dimension_condition fun n d t => C (n, d, t)

def polynomial_system_bounds_1 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F →
    binary_form_size_condition (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def uniform_system_bounds (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F →
    ridout_polynomial_bound (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem polynomial_bound_iff_real_parameter (C : ℕ → ℕ → ℕ → ℕ) : ridout_binary_size_spec C ↔ admissible_complexity_condition effective_ridout_condition_1 C := Iff.rfl

theorem degree_bound_iff_real_parameter (C : ℕ → ℕ → ℕ → ℕ) : effective_ridout_bound C ↔ admissible_bound_condition effective_ridout_condition_1 C := Iff.rfl

theorem dimension_bound_iff_real_parameter (C : ℕ → ℕ → ℕ → ℕ) : ridout_constant_spec C ↔ admissible_polynomial_bound_1 effective_ridout_condition_1 C := Iff.rfl

theorem degree_dimension_parameters :
    degree_dimension_condition 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end w_arith.Roth_1
