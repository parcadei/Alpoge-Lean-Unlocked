import P.BoundedFiltration_M77482

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1

namespace ProjectiveVarieties_1.ShafarevichVarieties_2

variable {N : ℕ} {A : Type} [CommRing A]

structure FiberwisePrimePresentation (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated_1 (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_1 I φ x

def exists_move_with_fiberwise_prime_comap (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, FiberwisePrimePresentation n ((move g I).comap (map O.subtype))

def BoundedFiltration (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond_1 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated_1 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond_1 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I →
      (∀ v ∉ S, exists_move_with_fiberwise_prime_comap n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → BoundedFiltration a 0 fun N d r => (2 * r) ^ G (N + d + a)

def intermediate_field_valuation_extension_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → BoundedFiltration a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties_1.ShafarevichVarieties_2
