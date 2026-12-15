import P.ValuationGrowthHypotheses_M62815
import P.FiniteRelationWitnesses_M99403

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1.EffectiveForm_1

def BlockNormalForm : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → iterated_derivative_bound O F → iterated_derivative_bound O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure EffectiveReductionBounds : Prop where
  half_support_integral : substitution_and_coefficient_derivation_laws → BlockNormalForm
  paired_coordinate_map_2 : primrec_computable_arithmetic_closure → substitution_and_coefficient_derivation_laws → BlockNormalForm → bounded_log_height_finset_cover → shafarevich_finiteness_condition_2 → complex_matrix_condition_4
  special_linear_polynomial_derivative_bound : substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → homogeneous_polynomial_valuation_tests → dedekind_ideal_condition_11 → ideal_parameter_bound → ValuationGrowthHypotheses

end SmoothHypersurfaces_1.EffectiveForm_1
