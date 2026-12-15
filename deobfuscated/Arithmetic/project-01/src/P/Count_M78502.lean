import P.PolynomialSizeBounds_M82975

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces_1.EffectiveForm_1

def cond_1 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|

def shafarevich_finiteness_condition_2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)),
  F.IsHomogeneous d → IsSmoothForm_1 F → ∃ g : GL (Fin n) K, ∀ α,
    Height.logHeight₁ ((subst g.val (map (algebraMap _ K) F)).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * cond_1 S

def shafarevich_finiteness_2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (F : MvPolynomial (Fin n) ℤ) (D : ℤ),
  F.IsHomogeneous d → D ≠ 0 → (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert F (Set.range fun j => pderiv j F))) →
    ∃ g : GL (Fin n) ℤ, ∀ α, |(subst g.val F).coeff α| ≤ (2 * |D|) ^ G (n + d)

def Szpiro_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
  (∀ v ∉ S, GoodReduction_1 v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
    Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * cond_1 S

def Count_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond_1 S) ∧ ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
    (∀ v ∉ S, GoodReduction_1 v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

end SmoothHypersurfaces_1.EffectiveForm_1
