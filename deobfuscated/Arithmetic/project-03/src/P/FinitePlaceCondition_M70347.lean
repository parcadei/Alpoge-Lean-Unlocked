import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open CategoryTheory AlgebraicGeometry NumberField Neron_1

def valuation_bound_condition_10 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : AbelianVariety_1 K)
  (O : ValuationSubring K) (G : affine_group_type O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ stable_under_base_changed_endomorphism O.subtype G) → GeometricallyConnected G.X.hom

def finite_place_condition_5 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
  (𝒩 : SmoothSeparatedModel A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → RelativeSlopeMeasure 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ smooth_model_condition 𝒩

def valuation_extension_condition_225 : Prop := ramification_subgroup_condition → bounded_polynomial_configuration → CMFieldProperties_1 → valuation_bound_condition_10 → finite_place_condition_5

end w_arith.AbelianHeights_1.WeierstrassModelHeights
