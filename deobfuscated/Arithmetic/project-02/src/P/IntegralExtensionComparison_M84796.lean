import Mathlib

noncomputable section

open NumberField
open scoped TensorProduct

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.adjoin_base_change_eq_top

theorem integral_extension_comparison (F E E' : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Field E'] [NumberField E'] [Algebra F E'] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : Algebra E L) (_ : Algebra E' L), IsScalarTower F E L ∧ IsScalarTower F E' L := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (E ⊗[F] E')
  let _ : Field (E ⊗[F] E' ⧸ M) := Ideal.Quotient.field M
  let mul_inv_mul_cancel_1 : Algebra E' (E ⊗[F] E' ⧸ M) :=
    ((Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : E' →ₐ[F] E ⊗[F] E').toRingHom).toAlgebra
  have h_loc_18738 : IsScalarTower F E' (E ⊗[F] E' ⧸ M) := IsScalarTower.of_algebraMap_eq fun x => by
    show Ideal.Quotient.mk M (algebraMap F (E ⊗[F] E') x) =
      Ideal.Quotient.mk M (Algebra.TensorProduct.includeRight (algebraMap F E' x))
    rw [AlgHom.commutes]
  have : CharZero (E ⊗[F] E' ⧸ M) := charZero_of_injective_algebraMap (algebraMap F (E ⊗[F] E' ⧸ M)).injective
  have : Module.Finite F (E ⊗[F] E' ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F M).toLinearMap (Ideal.Quotient.mkₐ_surjective F M)
  have hfin : Module.Finite ℚ (E ⊗[F] E' ⧸ M) := Module.Finite.trans F _
  have exists_extension_matrix_data : NumberField (E ⊗[F] E' ⧸ M) := @NumberField.mk _ _ ‹_› (by convert hfin; exact Subsingleton.elim _ _)
  exact ⟨E ⊗[F] E' ⧸ M, inferInstance, exists_extension_matrix_data, inferInstance, inferInstance, mul_inv_mul_cancel_1, inferInstance, h_loc_18738⟩

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness.adjoin_base_change_eq_top
