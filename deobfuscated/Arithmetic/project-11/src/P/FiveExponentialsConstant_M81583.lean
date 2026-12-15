import P.ModelLiftingPrinciples_M62208
import P.ExtensionDegreeBoundOfFunctions_M41202

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 _root_.AbcStatement_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 CountingFieldsBounds_1.subgroup_growth_polynomial_condition

def fiveExponentialsConstant_1 (d g : ℕ) : ℕ := tower_1 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials_1 : Prop := UnramifiedOutsideWith_1 fiveExponentialsConstant_1 ∧
  DiscriminantMultiplicityWith_1 fiveExponentialsConstant_1 ∧ NearlyLinearWith_1 fiveExponentialsConstant_1 ∧ MalleUpperWith_1 fiveExponentialsConstant_1 ∧
      ClassGroupTorsionWith_1 fun d l g => fiveExponentialsConstant_1 ((d + 1) * l) g

def class_field_degree_bound (n c g : ℕ) : ℕ := tower_1 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def class_group_condition : Prop :=
  minpoly_coefficient_bound → global_absolute_value_condition_3 → place_bound_condition_2 → local_absolute_value_condition_17 →
      subgroup_growth_polynomial_condition.intermediate_field_bound_24 class_field_degree_bound

def class_group_condition_1 : Prop := (∀ d g, class_group_bound (subgroup_growth_polynomial_condition.extension_degree_bound_of_functions subgroup_growth_polynomial_condition.intermediate_degree_bound
    class_field_degree_bound) d g ≤
  fiveExponentialsConstant_1 d g) ∧ ∀ d l g, iterated_complexity_bound fiveExponentialsConstant_1 d l g ≤ fiveExponentialsConstant_1 ((d + 1) * l) g

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
