module
public import P.SmoothSeparatedModel_M13683

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module Neron_1

def uniform_height_conjecture (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety_1 K),
    AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.local_reduction_condition_2 w) →
    ∀ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, m.Regular_1 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def ternary_arithmetic_bound_condition (C : ℕ → ℕ → ℕ → ℕ) : Prop := uniform_height_conjecture C fun K _ _ A m H =>
  Eventually_1 K A.coordinate_field_of_two_families fun L' K' _ _ _ _ _ =>
    model_height_condition m (smoothMultipliers_1 L' (𝓞 L') (m.base_change_volume_form L' K')) H

def uniform_degree_condition_3 (C : ℕ → ℕ → ℕ → ℕ) : Prop := uniform_height_conjecture C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety_1 L') [Algebra A.coordinate_field_of_two_families A'.coordinate_field_of_two_families],
    IsCompositum_1 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.coordinate_field_of_two_families A'.coordinate_field_of_two_families) →
      ∀ 𝒩 : SmoothSeparatedModel A' (𝓞 L'), 𝒩.lang_silverman_conjecture ∨ IsProper 𝒩.hom →
        model_height_condition m (𝒩.root_relation_subgroup (m.base_change_volume_form L' A'.coordinate_field_of_two_families)) H

def uniform_height_bound_condition_1 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  uniform_height_conjecture C fun K _ _ _ m H => m.lang_silverman_constant ≤ ((finrank ℚ K * H : ℝ) : EReal)

def height_bound_conjecture : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.local_reduction_condition_2 w) ∧
    ∃ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, m.Regular_1 ∧ ∀ m' : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim,
      m'.Regular_1 ↔ ∃ a : K, m'.base_change_volume_form K A.coordinate_field_of_two_families = algebraMap K A.coordinate_field_of_two_families a • m.base_change_volume_form K A.coordinate_field_of_two_families

end w_arith.AbelianHeights_1.Dual
