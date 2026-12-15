import Mathlib

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.is_search_approximation.FieldIdeal

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem exists_character_ker_ge_ideal [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (blo_104 : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, h_loc_2800⟩ := Ideal.exists_le_maximal J blo_104
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h_loc_2800 hx)
  simp [RingHom.mem_ker, this]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.is_search_approximation.FieldIdeal
