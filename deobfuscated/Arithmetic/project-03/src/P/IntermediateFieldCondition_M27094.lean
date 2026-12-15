import P.SmoothSeparatedModel_M13683

namespace w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
open AlgebraicGeometry NumberField Neron_1

def intermediate_field_condition_70 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety_1 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety_1 L) (ψ : A.coordinate_field_of_two_families →+* A'.coordinate_field_of_two_families) (𝒩 : SmoothSeparatedModel A' (𝓞 L)),
      IsCompositum_1 a (algebraMap K _) (algebraMap L _) ψ ∧ 𝒩.lang_silverman_conjecture

end w_arith.AbelianHeights_1.bombieri_lang_height_hypothesis
