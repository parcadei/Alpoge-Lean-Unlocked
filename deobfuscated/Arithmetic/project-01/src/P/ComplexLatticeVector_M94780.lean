module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def period_matrix_set (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def complex_lattice_vector_2 {M : ℕ} (c : Der_100 g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def polynomial_theta_summand (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  eval (complex_lattice_vector_2 c n) P * exp (Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ τ *ᵥ complex_lattice_vector_2 c n) +
    2 * Real.pi * I * (complex_lattice_vector_2 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def period_polynomial_value (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Der_100 g M) : ℂ :=
  ∑' n : Fin g → ℤ, polynomial_theta_summand M P τ c n

def matrix_quadratic_poly (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def matrix_function_regularity (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ period_matrix_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def differential_chart_condition : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ period_matrix_set g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : Der_100 g M) (n : Fin g → ℤ), ‖polynomial_theta_summand M P τ c n‖ ≤ b n

def continuous_differential_condition_2 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : Der_100 g M),
    matrix_function_regularity (fun τ => period_polynomial_value M P τ c) ∧
    ContinuousOn (fun τ => period_polynomial_value M P τ c) (period_matrix_set g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => period_polynomial_value M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ period_matrix_set g} ∧
    ∀ τ ∈ period_matrix_set g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => period_polynomial_value M P (τ + t • D) c)
        (period_polynomial_value M (P * matrix_quadratic_poly D) τ c) 0

def lattice_differential_continuity_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M),
    theta_value_at_level M τ c = period_polynomial_value M 1 τ c ∧
      (τ ∈ period_matrix_set g → ∀ p : upper_triangular_indices g,
        period_upper_entry M τ c p = period_polynomial_value M (X p.1.1 * X p.1.2) τ c)

def complex_lattice_continuous_derivative_condition : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g)) →
    ∀ P : MvPolynomial σ ℂ, matrix_function_regularity (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (period_matrix_set g)

def derivation_divergence_regularity : Prop :=
  ∀ g M : ℕ, (∀ c : Der_100 g M, matrix_function_regularity (fun τ => theta_value_at_level M τ c) ∧
      ContinuousOn (fun τ => theta_value_at_level M τ c) (period_matrix_set g)) ∧
    ∀ f : Frame g M, matrix_function_regularity (fun τ => derivation_divergence M τ f) ∧
      ContinuousOn (fun τ => derivation_divergence M τ f) (period_matrix_set g)

def siegel_vanishing_of_eventually_zero : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), matrix_function_regularity F →
    ∀ τ₀, Siegel_1 τ₀ → (∀ᶠ τ in 𝓝[{τ | Siegel_1 τ}] τ₀, F τ = 0) → ∀ τ, Siegel_1 τ → F τ = 0

def preconnected_siegel_nonzero_locus : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), matrix_function_regularity F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ Siegel_1 τ ∧ F τ ≠ 0}

def differential_continuity_hypothesis_1 : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, matrix_function_regularity (F s) ∧ ContinuousOn (F s) (period_matrix_set g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, Siegel_1 τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, Siegel_1 τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel_1 τ} ∧
        ∀ τ, Siegel_1 τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def continuous_derivative_condition_13 : Prop := differential_chart_condition → continuous_differential_condition_2

def differentiable_family_condition_6 : Prop := continuous_differential_condition_2 → lattice_differential_continuity_condition

def continuous_differential_condition_9 : Prop :=
  continuous_differential_condition_2 → lattice_differential_continuity_condition → complex_lattice_continuous_derivative_condition → derivation_divergence_regularity

def continuous_derivative_condition_12 : Prop :=
  complex_lattice_continuous_derivative_condition → siegel_vanishing_of_eventually_zero → preconnected_siegel_nonzero_locus →
    differential_continuity_hypothesis_1

end w_arith.AbelianHeights_1
