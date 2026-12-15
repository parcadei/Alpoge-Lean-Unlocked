import P.NumberFieldCoordinateConditions_M69038
import P.ExistsNonzeroCoeffExpansion_M84149

set_option autoImplicit false
namespace UniformBounds_1.IntermediateFieldBases_1
open IntermediateField

theorem fourier_expansion_add : UniformBounds_1.valuation_extension_condition_74 := by
  classical
  intro exists_homogeneous_of_bounded_polynomial sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : FiniteGenerationPrinciple fun k K _ _ _ => GT.GeneralType_1 k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine absolute_value_bound_of_fg h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine reduce_to_relatively_closed_field h F fun Ω R _ _ _ _ _ _ exists_iterate_stable_prime_subset a b => ?_
  obtain ⟨h_loc_11233, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨definable_relation_of_terms, n', y, D, -, -, h_loc_25147, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D h_loc_11233 tb
    ⟨definable_relation_of_terms, h_loc_25147, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ exists_iterate_stable_prime_subset b a

end UniformBounds_1.IntermediateFieldBases_1
