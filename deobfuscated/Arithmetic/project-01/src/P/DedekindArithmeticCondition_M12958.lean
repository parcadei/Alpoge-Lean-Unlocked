import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.AnalyticLocalSection_M34617
import P.AbelianUniformizationCondition_M17225

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain int_106
variable {K F : Equ_100}

def dedekind_arithmetic_condition_69 : Prop :=
  ∀ (K : Equ_100) (X : Abe_100 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ WittCoordinateLift X σ), AbelianUniformizationCondition t u →
    ∃ v : (Fin (dim X) → ℂ) →+ WittCoordinateLift X τ, AbelianUniformizationCondition t v

end PairedCoreHypotheses
