import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144
import P.ExistsPreimageOfAlgebraic_M04378
import P.DistLeOfRareResidueError_M44587

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K int_106
noncomputable section
namespace finite_place_sum.K

theorem exists_algebraic_lift_ex (e : Alg_100 →+* ℂ) : ∃ E : ℚ → Alg_100, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => exists_preimage_of_algebraic_2 e (AdjointGeneratingTriple.algebraic_ex_rational t)
  exact ⟨E, hE⟩

end finite_place_sum.K

end
