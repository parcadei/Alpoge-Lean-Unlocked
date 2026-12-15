module
public import P.Data_M97282

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def ridout_bound (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def ridout_condition (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * ridout_bound n (1 / κ) ≤ 1

def adic_lifting_index (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def ridout_form_condition (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def binary_polynomial_growth (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 → C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (adic_lifting_index x y) →
    ((d : ℝ) - κ - β) * Real.log (adic_lifting_index x y) < Real.log |(exists_partial_specialization_lift F x y : ℝ)|

def effective_ridout_condition : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ridout_condition n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_polynomial_growth d κ β C F

def ridout_binary_growth_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ridout_condition n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_polynomial_growth d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def exists_computable_ridout_bound : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ ridout_binary_growth_spec fun n d t => C (n, d, t)

def degree_growth_condition_with_real_parameter (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def ridout_binary_form_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, degree_growth_condition_with_real_parameter n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_polynomial_growth d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def effective_ridout_bound_2 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (coefficientNorm_1 f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def effective_ridout_bound_1 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, effective_ridout_bound_2 d ε C

def binary_bound_condition (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → effective_ridout_bound_2 d (1 / ((t : ℝ) + 1)) (C d t)

def ridout_approximation_condition : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ binary_bound_condition fun d t => C (d, t)

theorem ridout_exponent_admissible : ridout_condition 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [ridout_bound, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem ridout_parameter_estimate : degree_growth_condition_with_real_parameter 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem coprime_cubic_specialization :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ exists_partial_specialization_lift (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [exists_partial_specialization_lift]

end w_arith.Roth_1
