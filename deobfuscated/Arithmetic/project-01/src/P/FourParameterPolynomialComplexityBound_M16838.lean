import P.Positivity_M36938
import P.UniformSectionFrameBounds_M00167

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.arithmetic_polynomial_degree_bound
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def lattice_fourier_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * theta_series_lattice_term τ 0 (fun j => v j + M * k.1 j) *
    theta_series_lattice_term τ 0 (fun j => v' j + M * k.2 j)

def extend_coordinate_data (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, lattice_fourier_term M τ F v v' k

def complex_polynomial_pair_eval (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def theta_vanishing_at_rational_grid : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  Siegel_1 τ → (∀ c : Der_100 g M × Der_100 g M, theta_polynomial_value τ c P = 0) → ∀ a a' : Fin g → Fin M,
    extend_coordinate_data M τ (complex_polynomial_pair_eval P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def four_parameter_polynomial_complexity_bound (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def theta_frame_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * four_parameter_polynomial_complexity_bound (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def recursive_elimination_bound (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def substitution_identity : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), NumberFieldEmbeddings_1.Med_100 τ → recursive_elimination_bound g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (lattice_fourier_term M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else lattice_fourier_term M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖theta_series_lattice_term τ 0 v * theta_series_lattice_term τ 0 v'‖

end w_arith.AbelianHeights_1.GradedOperatorExpansion.arithmetic_polynomial_degree_bound
