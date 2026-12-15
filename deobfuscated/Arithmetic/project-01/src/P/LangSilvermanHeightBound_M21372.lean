module
public import P.UniformHeightConjecture_M60722

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open NumberField IsDedekindDomain Module Neron_1

def lang_silverman_height_bound_1 (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K) (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim)
    (H : ℝ) : Prop := model_height_condition m (smoothMultipliers_1 K (𝓞 K) (m.base_change_volume_form K A.coordinate_field_of_two_families)) H ∧
  ∀ 𝒩 : SmoothSeparatedModel A (𝓞 K), 𝒩.lang_silverman_conjecture → model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families)) H

def affine_model_height_condition (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K),
    AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.local_reduction_condition_2 w) →
    ∀ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, m.Regular_1 → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def polynomial_expansion_bound (C : ℕ → ℕ → ℕ) : Prop := affine_model_height_condition C fun K _ _ A m E => ∀ H,
  (Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ => model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H) →
    lang_silverman_height_bound_1 K A m (H + E)

def affine_model_lang_silverman_height_condition (C : ℕ → ℕ → ℕ) : Prop := affine_model_height_condition C lang_silverman_height_bound_1

end w_arith.AbelianHeights_1.RelativeForm_1
