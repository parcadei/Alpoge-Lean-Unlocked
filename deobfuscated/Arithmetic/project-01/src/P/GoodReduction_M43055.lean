import P.ProjectiveKobayashiChain_M78943

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces_1.Quantitative_1

def GoodReduction_1 {n : ℕ} {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (F : MvPolynomial (Fin n) K) : Prop := ∃ (a : Kˣ) (g : GL (Fin n) K)
  (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
    map (v.valuation K).valuationSubring.subtype F₀ = C (a : K) * subst g.val F ∧ IsSmoothForm_1 F₀

def Szpiro_1 : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
    (∀ v ∉ S, GoodReduction_1 v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤
        c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def shafarevich_finiteness_3 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K), ∀ F : MvPolynomial (Fin n) K,
    F.IsHomogeneous d → (∀ v ∉ S, GoodReduction_1 v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

def shafarevich_finiteness_1 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm_1 F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

end SmoothHypersurfaces_1.Quantitative_1
