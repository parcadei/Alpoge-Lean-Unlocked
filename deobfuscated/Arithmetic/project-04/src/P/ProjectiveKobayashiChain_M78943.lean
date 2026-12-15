import Mathlib

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces_1

def IsSmoothForm_1 {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k), eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0

def subst {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := aeval (fun i => ∑ j, C (g i j) * X j) F

def polynomial_degree_condition_1 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d → IsSmoothForm_1 F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

def shafarevich_finiteness_condition_2 : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (F : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)), F.IsHomogeneous d → IsSmoothForm_1 F →
      ∃ g : GL (Fin n) K, ∀ α, Height.logHeight₁ ((subst g.val (map (algebraMap _ K) F)).coeff α) ≤
        C * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def shafarevich_finiteness_2 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∃ c κ : ℕ, ∀ (F : MvPolynomial (Fin n) ℤ) (D : ℤ),
  F.IsHomogeneous d → D ≠ 0 → (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert F (Set.range fun j => pderiv j F))) →
    ∃ g : GL (Fin n) ℤ, ∀ α, |(subst g.val F).coeff α| ≤ c * |D| ^ κ

def local_series_growth {n : ℕ} (d : ℕ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ α, DifferentiableOn ℂ (fun t => (Φ t).coeff α) (Metric.ball 0 1)) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (Φ t).IsHomogeneous d ∧ IsSmoothForm_1 (Φ t)

inductive ProjectiveKobayashiChain {n : ℕ} (d : ℕ) (F : MvPolynomial (Fin n) ℂ) : ℝ → MvPolynomial (Fin n) ℂ → Prop
  | refl : ProjectiveKobayashiChain d F 0 F
  | move (L : ℝ) (G : MvPolynomial (Fin n) ℂ) (g : GL (Fin n) ℂ) : ProjectiveKobayashiChain d F L G → ProjectiveKobayashiChain d F L (subst g.val G)
  | step (L : ℝ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) (a : ℂ) : local_series_growth d Φ → ‖a‖ < 1 → ProjectiveKobayashiChain d F L (Φ 0) →
      ProjectiveKobayashiChain d F (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (Φ a)

def Hyperbolic_1 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ F G : MvPolynomial (Fin n) ℂ,
  (∀ ε > (0 : ℝ), ∃ L < ε, ProjectiveKobayashiChain d F L G) → ∃ g : GL (Fin n) ℂ, G = subst g.val F

end SmoothHypersurfaces_1
