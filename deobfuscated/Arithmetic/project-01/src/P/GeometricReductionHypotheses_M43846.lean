import P.BoundedFiltration_M59368
import P.WittCoordinateLift_M44114

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1 ProjectiveVarieties_1.ShafarevichVarieties_2

namespace ProjectiveVarieties_1.BirationalCase_1

variable {N : ℕ} {K : Type} [Field K]

def IsFunctionField_1 (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def PointTransferHypotheses (n d : ℕ) [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  FiberwisePrimePresentation n I ∧ (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 I x → GT.GeneralType_1 K R) ∧
      ∀ v ∉ S, exists_move_with_fiberwise_prime_comap n (v.valuation K).valuationSubring I

def Birational_1 (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), IsFunctionField_1 (I.map (map (algebraMap K L))) x ∧
    IsFunctionField_1 (J.map (map (algebraMap K L))) x'

def Szpiro_1 : Prop := ∀ N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), PointTransferHypotheses n d S I →
    ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
      (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) L), finrank ℚ L ≤ c ∧
      IsFunctionField_1 (I.map (map (algebraMap K L))) x ∧ IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧
      aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤ c * cond_1 S

def GeometricReductionHypotheses : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, PointTransferHypotheses n d S I → ∃ J ∈ T, Birational_1 (AlgebraicClosure K) I J

def shafarevich_finiteness_3 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, PointTransferHypotheses n d S I → ∃ J ∈ T, Birational_1 K I J

end ProjectiveVarieties_1.BirationalCase_1
