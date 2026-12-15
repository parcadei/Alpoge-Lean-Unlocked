module
public import P.UniformHeightConjecture_M60722
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open CategoryTheory AlgebraicGeometry MonObj NumberField Neron_1 Dual

def smooth_model_condition_1 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety_1 L} (𝒩 : SmoothSeparatedModel A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.tangent_finrank_eq_trdeg_of_adjoin_eq_top

def lang_silverman_bound_1 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
  (m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim) (𝒩 : SmoothSeparatedModel A (𝓞 K)), m.Regular_1 →
  smooth_model_condition_1 𝒩 ∨ IsProper 𝒩.hom → ∀ H, model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families)) H ↔
    Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ => model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H

def uniform_model_height_condition (C : ℕ → ℕ → ℕ → ℕ) : Prop := uniform_height_conjecture C fun K _ _ A m H =>
  ∀ 𝒩 : SmoothSeparatedModel A (𝓞 K), smooth_model_condition_1 𝒩 ∨ IsProper 𝒩.hom →
    model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families)) H

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
