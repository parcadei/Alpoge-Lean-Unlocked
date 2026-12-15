module
public import P.EquivariantVectorCovectorFamily_M40813

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def exists_smooth_local_coordinates_1 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  IsSmoothPlace_1 L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, AnalyticGroupCoordinatesAtOne w O T

def dedekind_field_hypothesis_9 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), IsSmoothPlace_1 L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def finsum_le_height_threshold_of_local_bounds : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AffineFunctionFieldModel L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.local_height_contribution w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.height_threshold_1

def fractional_ideal_place_weight {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * placeOrder_1 w (Ideal.absNorm w.asIdeal : L) /
    placeOrder_1 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def scaled_log_norm_le_finsum_place_weights : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ complexity_select_option : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, IsAbovePlace_1 w (complexity_select_option w)) ∧
    (Function.support fun w => fractional_ideal_place_weight w (complexity_select_option w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, fractional_ideal_place_weight w (complexity_select_option w) I

def exists_compositum_preserving_transcendence_basis : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    IsCompositum_1 (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def exists_common_place_above_in_compositum : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  IsCompositum_1 (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  IsAbovePlace_1 w w₁ → IsAbovePlace_1 w w₃ →
  ∃ (L₄ padic_subfield : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field padic_subfield)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ padic_subfield) (_ : Algebra K padic_subfield) (_ : Algebra K₁ padic_subfield) (_ : Algebra K₃ padic_subfield) (_ : Algebra L₁ padic_subfield)
    (_ : Algebra L₃ padic_subfield)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ padic_subfield) (_ : IsScalarTower L₁ K₁ padic_subfield) (_ : IsScalarTower K K₁ padic_subfield)
    (_ : IsScalarTower L₃ L₄ padic_subfield) (_ : IsScalarTower L₃ K₃ padic_subfield) (_ : IsScalarTower K K₃ padic_subfield)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    IsAbovePlace_1 w₁ w₄ ∧ IsAbovePlace_1 w₃ w₄ ∧
    IsCompositum_1 (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ padic_subfield) (algebraMap K padic_subfield) ∧
    IsCompositum_1 (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ padic_subfield) (algebraMap K₁ padic_subfield)

def ideal_count_le_place_order_of_regular_smul : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = smoothMultipliers_1 L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, IsSmoothPlace_1 L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → RegularOn_1 L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ placeOrder_1 w c

def log_lattice_top_form_representation : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), InLogLattice_1 O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
