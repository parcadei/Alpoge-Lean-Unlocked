import P.UnramifiedOutsideWith_M23269

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open w_arith w_arith.Variants_1 w_arith.Variants_1.ExplicitInequalities_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 CountingFields_1

def prime_degree_condition : Prop :=
  ∀ C : ℕ → ℕ → ℕ, NumberFieldIdeals_1.ArithmeticModel.discriminant_dvd_rank_power → uniform_bivariate_bound C → UnramifiedOutsideWith_1
      (class_group_bound C)

def arithmetic_bound_condition_3 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideWith_1 C → DiscriminantMultiplicityWith_1 C

def arithmetic_reduction_condition_2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityWith_1 C → NearlyLinearWith_1 C

def arithmetic_growth_hypothesis_1 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, NumberFieldIdeals_1.ArithmeticModel.exists_index_pow_dvd_discr → UnramifiedOutsideWith_1 C → MalleUpperWith_1
      C

def arithmetic_condition_5 : Prop := ∀ C : ℕ → ℕ → ℕ, NumberFieldIdeals_1.ArithmeticModel.radical_discriminant_support →
    NumberFieldIdeals_1.ArithmeticModel.radical_class_card_bound →
  UnramifiedOutsideWith_1 C → class_group_bound_spec (iterated_complexity_bound C)

def auxiliary_bound_statement : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, class_group_bound_spec C → ClassGroupTorsionWith_1 C

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
