import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.ExistsSubquotientOrderHom_M74613
import P.WittCoordinateLift_M82723

namespace ComplexArithmetic

open int_106
variable {p : ℕ} [Fact p.Prime]

theorem exists_automorphism_between_embeddings_1 {Ω : Type} [Field Ω] [CharZero Ω] (e e' : Alg_100 →+* Ω) :
    ∃ σ : RingAut Alg_100, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  let _ : Algebra Alg_100 Ω := e.toAlgebra
  have : IsScalarTower ℚ Alg_100 Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' Alg_100).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes Alg_100 z⟩

end ComplexArithmetic
