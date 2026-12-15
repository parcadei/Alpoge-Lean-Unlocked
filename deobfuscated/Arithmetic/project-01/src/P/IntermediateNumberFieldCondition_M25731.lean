module
public import P.SmoothSeparatedModel_M13683

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open AlgebraicGeometry NumberField Neron_1

def intermediate_number_field_condition_7 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
  (A : AbelianVariety_1 K), A.dim = g ∧ ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L),
    ∃ (A' : AbelianVariety_1 L) (ψ : A.coordinate_field_of_two_families →+* A'.coordinate_field_of_two_families) (𝒩 : SmoothSeparatedModel A' (𝓞 L)),
      IsCompositum_1 a (algebraMap K _) (algebraMap L _) ψ ∧ IsProper 𝒩.hom

end w_arith.AbelianHeights_1.Dual
