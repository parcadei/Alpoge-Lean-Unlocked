module
public import P.AffineFunctionFieldModel_M24128

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain Height Module

def dedekind_field_condition_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (ι : Type) [Fintype ι] (y : ι → L) (a : L) (N : ℕ) (b : ℝ),
    y ≠ 0 → a ≠ 0 → 0 < N → 0 < b →
    (∀ w : HeightOneSpectrum (𝓞 L),
      ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.local_height_contribution w) →
    (∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s)) →
    m.lang_silverman_constant ≤
      ((2 * logHeight y + finrank ℚ L * (Real.log N - Real.log b) : ℝ) : EReal)

def le_local_height_of_le_relative_values : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ),
    (∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L K']
      [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
        (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace_1 w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        ∀ t ∈ m.relative_place_values w w' O, ℓ ≤ t) →
    (ℓ : EReal) ≤ m.local_height_contribution w

def relative_place_values_lower_bound : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℝ)
    (L' L'' : Type) [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L L']
    [Algebra L L''] [Algebra L' L''] [IsScalarTower L L' L'']
    (K' K'' : Type) [Field K'] [Field K''] [Algebra L' K'] [Algebra K K'] [Algebra L'' K'']
    [Algebra K K''] [Algebra K' K''] [Algebra L' K''] [IsScalarTower L' L'' K'']
    [IsScalarTower L' K' K''] [IsScalarTower K K' K'']
    (w' : HeightOneSpectrum (𝓞 L')) (w'' : HeightOneSpectrum (𝓞 L'')) (h_arg_3680 : ValuationSubring K''),
    IsAbovePlace_1 w' w'' →
    (∀ c : L'', algebraMap L'' K'' c ∈ h_arg_3680 ↔ w''.valuation L'' c ≤ 1) →
    (∀ t ∈ m.relative_place_values w w'' h_arg_3680, ℓ ≤ t) →
    (∀ c : L', algebraMap L' K' c ∈ h_arg_3680.comap (algebraMap K' K'') ↔ w'.valuation L' c ≤ 1) ∧
      (∀ t ∈ m.relative_place_values w w' (h_arg_3680.comap (algebraMap K' K'')), ℓ ≤ t)

end w_arith.AbelianHeights_1
