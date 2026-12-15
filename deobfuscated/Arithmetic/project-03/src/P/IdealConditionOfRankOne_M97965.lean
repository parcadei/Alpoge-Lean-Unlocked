module
public import P.EffectiveFormBoundMono_M21847
public import P.SpecialiseInlVar_M14701
public import P.AevalSumAlgEquiv_M78093
public import P.LeftWeightLeDegree_M60991
public import P.BoundedRenameOfInjective_M13187
public import P.AevalSpecialise_M86027
public import P.CoeffHomogeneousComponent_M65365
public import P.BoundedOfLift_M50380
public import P.InvariantSpanOfBoundedGenerators_M17569

@[expose] public section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33

theorem ideal_condition_of_rank_one {G G' : ℕ → ℕ} (h_loc_18270 : theta_locus_at 1 G G')
    (h_arg_5671 : multivariate_polynomial_condition_6 G) (hR : RankOneRootRelations G) : witt_growth_of_homogeneous_siegel_kernel G' :=
  ideal_condition_of_rank_one_relations
    (polynomial_specialization_principle polynomial_family_theorem polynomial_substitution_identity_2)
    (multivariate_polynomial_property_14 polynomial_family_theorem) polynomial_factorization_condition_3
    (homogeneous_polynomial_criterion polynomial_specialization_estimate) polynomial_presentation_property_1
    h_loc_18270 h_arg_5671 hR

theorem ideal_condition_of_valuation_parametrization (G G' : ℕ → ℕ) (h_loc_18270 : theta_locus_at 1 G G')
    (h : CommonModulusApproximation_1 G ∧ polynomial_jet_compatibility G ∧ ValuationRingParametrization G) : witt_growth_of_homogeneous_siegel_kernel G' :=
  ideal_condition_of_rank_one h_loc_18270 h.2.1.2.2.2.2.2.1 h.2.2.1

end w_arith.AbelianHeights_1.ExplicitInequalities_1
