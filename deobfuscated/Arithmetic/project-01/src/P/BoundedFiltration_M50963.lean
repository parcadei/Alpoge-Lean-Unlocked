import P.ResidueModelPolynomialVectorCondition_M04178

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1 ProjectiveVarieties_1.BirationalCase_1

namespace ProjectiveVarieties_1.FieldCase_1

variable {N : ℕ}

def Smooth_1 {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_1 I φ x

def GoodOutside_1 {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, Smooth_1 n ((move g I).comap (map (v.valuation K).valuationSubring.subtype))

def BoundedFiltration (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond_1 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated_1 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond_1 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I → GoodOutside_1 n S I →
      ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → BoundedFiltration a 0 fun N d r => (2 * r) ^ G (N + d + a)

def intermediate_field_valuation_extension_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → BoundedFiltration a b fun N d r => G (N + d + a + b + r)

def homogeneous_saturation_and_general_type {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ShafarevichVarieties_2.FiberwisePrimePresentation n I ∧ (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 I x → GT.GeneralType_1 K R

def projective_valuation_matrix_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), homogeneous_saturation_and_general_type n d I → GoodOutside_1 n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField_1 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond_1 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond_1 S) ∧
    ∀ I, homogeneous_saturation_and_general_type n d I → GoodOutside_1 n S I → ∃ J ∈ T, Birational_1 K I J

end ProjectiveVarieties_1.FieldCase_1
