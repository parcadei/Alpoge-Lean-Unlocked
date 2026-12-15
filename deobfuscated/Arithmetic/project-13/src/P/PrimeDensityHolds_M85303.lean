import P.PrimePowerEvaluation_M69035

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open w_arith.AllDegreesForm_1

namespace has_prime_density

theorem witt_frobenius_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : witt_vector_ring p → witt_vector_ring p) := by
  have h := (WittVector.frobeniusEquiv p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end has_prime_density

theorem prime_density_holds : has_prime_density := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : Ari_102.Pri_101.PolynomialElimination_2.RelationTerm dep, ∃ x : witt_vector_ring p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (has_prime_density.witt_frobenius_surjective p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
