import P.IntegralProjectiveFamily_M33888
import P.ValuationGrowthHypotheses_M66577

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1

namespace ProjectiveVarieties_1.EffectiveCase_1

def BoundedFiltration (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond_1 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated_1 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond_1 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I →
      (∀ v ∉ S, GoodReduction_1 n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → BoundedFiltration a 0 fun N d r => (2 * r) ^ G (N + d + a)

def intermediate_field_valuation_extension_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → BoundedFiltration a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties_1.EffectiveCase_1
