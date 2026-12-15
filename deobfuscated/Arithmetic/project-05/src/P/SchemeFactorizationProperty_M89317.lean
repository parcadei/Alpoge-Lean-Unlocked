module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma rational_map_degree_zero_bijective :
    Function.Bijective (algebraMap ℚ (binary_polynomial_spaces 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem scheme_factorization_property : structure_morphism_is_proper := by
  have : Algebra.FiniteType (binary_polynomial_spaces 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (binary_polynomial_spaces 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 rational_map_degree_zero_bijective
  unfold structure_morphism_is_proper rational_structure_map
  infer_instance

end w_arith.V.SchemeSetting_1
