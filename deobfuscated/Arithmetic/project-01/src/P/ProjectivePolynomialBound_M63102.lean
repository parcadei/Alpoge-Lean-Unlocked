import P.AnalyticLocalSection_M94713
import P.PolynomialExpressionBoundMapOfMonomial_M63895
set_option autoImplicit false

theorem ProjectiveVarieties_1.projective_polynomial_bound : ProjectiveVarieties_1.linear_system_solution_quot_size_bound := by
  intro N c A _ G κ j
  have r := fun f => (ProjectiveVarieties_1.local_section_differentiability_condition.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (ProjectiveVarieties_1.local_section_differentiability_condition.polynomial_expression_bound_map_of_monomials _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), ProjectiveVarieties_1.local_section_differentiability_condition.eval_eq_zero_iff_of_equiv G _, ProjectiveVarieties_1.local_section_differentiability_condition.exists_common_exceptional_integer G κ j, fun d h i => ?_,
    fun B _ ψ f => ProjectiveVarieties_1.local_section_differentiability_condition.exists_map_of_cone_preserving G _ ψ f⟩
  have q := ProjectiveVarieties_1.local_section_differentiability_condition.pderiv_weighted_sum_homogeneous (Fin.cons j κ) (fun l : Fin (c + 1) => (ProjectiveVarieties_1.local_section_differentiability_condition.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
