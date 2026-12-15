import P.ExistsFixedTripotentOfIdempotent_M50522

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open AlgebraicGeometry NumberField

def bogomolov_miyaoka_yau_condition : Prop := ∃ (C : SmoothCurve_1 ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.prime_matrix_condition_of_siegel_geometry ∧ ValuationPatchCover C f i

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
