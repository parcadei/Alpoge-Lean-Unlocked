module
public import P.RidoutExponentAdmissible_M21204

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def projective_height_1 (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def ridout_prime_weight (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def logSum_1 (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def effective_ridout_condition_1 (n d : ℕ) (κ : ℝ) : Prop := ridout_condition n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def binary_form_size_condition (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 → C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (adic_lifting_index x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (adic_lifting_index x y) < projective_height_1 (n - 1) (exists_partial_specialization_lift F x y)

def ridout_approximation_condition_1 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, effective_ridout_condition_1 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_form_size_condition n d κ β C F

def ridout_binary_size_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, effective_ridout_condition_1 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_form_size_condition n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ridout_local_condition : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ ridout_binary_size_spec fun n d t => C (n, d, t)

def ridout_polynomial_bound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 →
    C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (adic_lifting_index x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (adic_lifting_index x y) < ridout_prime_weight S (exists_partial_specialization_lift F x y) + ((n - 1 : ℕ) : ℝ) * logSum_1 S

def ridout_height_condition : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, effective_ridout_condition_1 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_polynomial_bound n d κ β C F

def effective_ridout_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, effective_ridout_condition_1 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_polynomial_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def effective_ridout_condition_6 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ effective_ridout_bound fun n d t => C (n, d, t)

def ridout_form_bound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (exists_partial_specialization_lift F x y).natAbs → l ∈ S) →
      Real.log (adic_lifting_index x y) < C * (1 + Real.log (CompatibleTorsionAction F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (adic_lifting_index x y) < ((n - 1 : ℕ) : ℝ) * logSum_1 S

def ridout_exponent_condition : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, effective_ridout_condition_1 n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_form_bound n d κ β C F

def ridout_constant_spec (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, effective_ridout_condition_1 n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → ridout_form_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ridout_bound_spec : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ ridout_constant_spec fun n d t => C (n, d, t)

def RidoutBound_1 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm_1 f) + logSum_1 S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def effective_ridout_condition_2 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RidoutBound_1 d ε C

def RidoutWith_1 (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound_1 d (1 / ((t : ℝ) + 1)) (C d t)

def effective_ridout_conjecture : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RidoutWith_1 fun d t => C (d, t)

def effective_ridout_bound_4 (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def ridout_bound_condition : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, effective_ridout_bound_4 ε C

def ridout_bound_at_reciprocal_successors (C : ℕ → ℕ) : Prop := ∀ t : ℕ, effective_ridout_bound_4 (1 / ((t : ℝ) + 1)) (C t)


theorem ridout_parameters : effective_ridout_condition_1 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem coprime_cubic_example :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ exists_partial_specialization_lift (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [exists_partial_specialization_lift]

end w_arith.Roth_1
