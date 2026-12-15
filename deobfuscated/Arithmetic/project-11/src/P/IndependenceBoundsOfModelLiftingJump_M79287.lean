import P.AtMostMono_M67740
import P.ProductRpowBound_M07795
import P.NormalClosureRestrictionIdentity_M53185
import P.ValuationReductionInTower_M67616
import P.PrimeStabilizerConditionOfMemInertia_M06117

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
open CountingFields_1

theorem independence_bounds_of_model_lifting_jump {C : ℕ → ℕ} (core : uniform_bivariate_bound C) :
    UnramifiedOutsideWith_1 (finite_family_bound_of_bounds C) ∧ DiscriminantMultiplicityWith_1 (finite_family_bound_of_bounds C) ∧
      NearlyLinearWith_1 (finite_family_bound_of_bounds C) ∧ MalleUpperWith_1 (finite_family_bound_of_bounds C) ∧
      ClassGroupTorsionWith_1 (torsionBound_1 (finite_family_bound_of_bounds C)) :=
  have h := unramified_outside_of_discriminant core
  ⟨h, discriminant_multiplicity_of_unramified h, nearly_linear_of_unramified_outside h, malle_upper_of_unramified_outside
      (NumberFieldIdeals_1.ArithmeticModel.adic_valuation_criterion_1 NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_holds
          NumberFieldIdeals_1.ArithmeticModel.adic_valuation_bound) h,
    class_group_torsion_of_prime_bound (torsion_bound_of_unramified h)⟩

end ExplicitBounds_1.CountingFieldsBounds_1.four_term_bounds
