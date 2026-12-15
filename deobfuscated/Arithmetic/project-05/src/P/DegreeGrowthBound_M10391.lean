module
public import P.RidoutExponentAdmissible_M21204
public import P.GraphCoordinates_M05058

@[expose] public section

namespace w_arith.Roth_1

def polynomial_degree_bound_three_params (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def polynomial_rank_bound (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def polynomial_complexity_bound_5 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (polynomial_degree_bound_three_params n d t + 1)

def polynomial_degree_bound_of_dimension_and_order (n d t : ℕ) : ℕ := polynomial_rank_bound (2 * (n - 1)) (polynomial_degree_bound_three_params n d t) + polynomial_complexity_bound_5 n d t + 4 * n

def polynomial_elimination_degree_bound (n d t : ℕ) : ℕ := 6 * polynomial_degree_bound_of_dimension_and_order n d t + polynomial_degree_bound_three_params n d t + 8 * (d + 2)

def auxiliary_degree_bound (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def elimination_degree_bound (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def elimination_bound (B : ℕ → ℕ) (n d t : ℕ) : ℕ := elimination_degree_bound (auxiliary_degree_bound (B (polynomial_elimination_degree_bound n d t)) (B (polynomial_elimination_degree_bound n d t)) (polynomial_elimination_degree_bound n d t)) d

def degree_growth_bound_3 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def unary_polynomial_degree_bound (t : ℕ) : ℕ := 12 * t + 11

def scaled_degree_growth_bound (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (degree_growth_bound_3 d t) d (unary_polynomial_degree_bound t) + 8 * (d + 2) * (t + 1))

end w_arith.Roth_1

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def initial_or_shifted_pair : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def initial_degree_pair (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def initial_tail_weight (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def exists_null_polynomial_nonzero_witt_eval (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (fun j => aeval (exists_universal_support_polynomial p (fun _ : Fin 3 => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (lift_binary_equation F j)) τ
      (initial_tail_weight γ₀ γ₁)
      (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (initial_or_shifted_pair j f)) ^ initial_degree_pair K (3 * h) j f) 2,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 3 => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (graph_coordinates F x y)) P ≠ 0

def auxiliary_exponent_condition (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ derivation_finset_prod D ≤ k * (1 + Real.log (CompatibleTorsionAction F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → exists_partial_specialization_lift F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    exists_null_polynomial_nonzero_witt_eval p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def degree_growth_condition_2 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def admissible_polynomial_family (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, degree_growth_condition_2 n d (polynomial_elimination_degree_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      auxiliary_exponent_condition n d (polynomial_elimination_degree_bound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def polynomial_identity_condition_4 : Prop := admissible_polynomial_family ridout_condition

def admissible_polynomial_bound (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_polynomial_growth d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def binary_form_bound (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → exists_partial_specialization_lift F x y ≠ 0 →
    C * (1 + Real.log (CompatibleTorsionAction F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(exists_partial_specialization_lift F x y : ℝ)|

def polynomial_reduction_condition_3 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → degree_growth_condition_2 n d k K h e t₀ κ → auxiliary_exponent_condition n d k K h e t₀ κ →
    DifferentialHypotheses (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 → binary_form_bound d κ (auxiliary_degree_bound J₀ Q k) F

def degree_growth_polynomial_complexity_condition : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → exists_partial_specialization_lift F 1 0 ≠ 0 → binary_form_bound d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, ridout_form_condition d F → binary_polynomial_growth d κ 0 (elimination_degree_bound C d) F

def binary_bound_of_ridout_spec : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, ridout_binary_form_bound C → binary_bound_condition (scaled_degree_growth_bound C)

end w_arith.Roth_1
