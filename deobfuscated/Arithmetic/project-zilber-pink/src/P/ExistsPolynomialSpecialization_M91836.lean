module
public import P.ExistsPolynomialQuotientPresentation_M92145
public import P.ExistsCommonNumberField_M23357

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

theorem exists_polynomial_specialization (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, PolynomialQuotientPresentation p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : Mat_100 (relation_term_degree dep) →₀ E), PeriodicSubmodule p K t → (∀ I (β : RelationTerm dep),
        p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_witt_exponential_coefficients (p := p)
  exact (exists_polynomial_quotient_presentation (dep := dep) hc K).imp fun π hπ =>
    ⟨integer_weight_polynomial p dep c K, hπ, fun E _ _ D t ht h_loc_11894 => exists_common_number_field hc D ht h_loc_11894⟩

end Ari_102.Pri_101.PolynomialElimination_2
