import P.IntegralValuationPresentation_M93984
import P.TransferInvariantValuationPredicate_M29425
set_option autoImplicit false
namespace ProjectiveVarieties_1.B

theorem spec_of_arithmetic_atlas : ArithmeticAtlasHypotheses → Spec := fun o E Ω R R' _ _ _ _ _ _ _ _ _ j fg li => by
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[E] R' := ⟨j, li.1⟩
  have g : UniformBounds_1.GeometricReductionHypotheses E R := fun a h => IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one E a
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible h.isIntegral)))
  exact coordinate_degree_condition.prime_specialization_of_uniformizer j' ((o.exists_ring_model_of_product_independence.1 E Ω R' R j' fg g li.2).2.1 _ _ (Module.Basis.ofVectorSpace E R).linearIndependent) li.2.1 fg

end ProjectiveVarieties_1.B
