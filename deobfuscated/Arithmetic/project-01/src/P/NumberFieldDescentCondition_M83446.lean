module
public import P.SmoothSeparatedModel_M13683

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open NumberField Module Neron_1

def number_field_descent_condition_1 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
  (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim), m.Regular_1 → ∃ h : ℝ, m.lang_silverman_constant = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ =>
      model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H) → h ≤ H

end w_arith.AbelianHeights_1.Dual
