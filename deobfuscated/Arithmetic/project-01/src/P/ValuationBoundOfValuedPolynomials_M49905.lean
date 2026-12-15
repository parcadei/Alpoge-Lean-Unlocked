import P.AnalyticGroupCoordinatesAtOne_M68290
import P.IsIntegralOfPrimeLocalTests_M61036
import P.AevalPreservesCongruence_M84446

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.FieldCase_1 ProjectiveVarieties_1.GeneralTypeCase_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace ProjectiveVarieties_1.G

theorem valuation_bound_of_valued_polynomials : ValuedPolynomialConditions → local_coordinates_polynomial_valuation_bound := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (is_polynomial_map N K), ∃ J', (∃ I ∈ 𝓘, Birational_1 K I J) → J' ∈ 𝓘 ∧ Birational_1 K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, Birational_1 K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.prime_finset_condition_6.symplectic_similitude_product_transport f' g'
  rw [PolynomialRelationIdeal.clear_denominators_of_polynomial_relation] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, PolynomialRelationIdeal.aeval_preserves_congruence φ f, g⟩

end ProjectiveVarieties_1.G
