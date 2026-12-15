module
public import P.BaseChangeCompatibility_M89142

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure PolynomialFiberCharts (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  exists_chart_for_parameter_fiber : Fin (r₁ + 1) → Fin (r + 1)
  polynomial_list_entry : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  degree_witness_eq : ∀ d, (polynomial_list_entry d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (exists_chart_for_parameter_fiber d) * polynomial_list_entry d
  integral_solution_of_inverse_matrices : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, exists_chart_for_parameter_fiber d = b ∧ aeval x (Φ d) ≠ 0

end Corollaries_1.LogCotangent_1
