import P.ProjectiveSpecializationBound_M89480
import P.DistLeOfRareResidueError_M95360
import P.ExistsColumnChoiceForDetProduct_M11388
set_option autoImplicit false
namespace UniformBounds_1.IdealFactors
theorem den (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformBounds_1.intermediate_field_polynomial_condition_5 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg exists_valuation_comparison_family g_of_lefschetz_and_symmetric_operators
  have t := transcendence_basis_of_map_of_trdeg_eq j exists_valuation_comparison_family.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ z t).1
  refine exists_quartic_duplication_matrix j t fg exists_valuation_comparison_family.tb exists_valuation_comparison_family.fg fr.1 g fun O o a b valuation_specialization_of_integral_generator => ?_
  obtain ⟨u, hu, e⟩ := g_of_lefschetz_and_symmetric_operators O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D u) ≤ 1 := mollify_support_and_fderiv O _ fun p q => valuation_specialization_of_integral_generator (D p) (fun y => ⟨_, (UniformBounds_1.RestrictedValuations.power_series_map_of_derivations j t d0.dual exists_valuation_comparison_family.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end UniformBounds_1.IdealFactors
