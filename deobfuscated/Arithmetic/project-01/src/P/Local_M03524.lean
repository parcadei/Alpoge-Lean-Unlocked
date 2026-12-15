import P.BoundedFiltration_M50963
import P.PointTransferHypotheses_M27466

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces_1.EffectiveCase_1 ProjectiveVarieties_1.BirationalCase_1 ProjectiveVarieties_1.FieldCase_1

namespace ProjectiveVarieties_1.GeneralTypeCase_1

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Local_1 (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def SameModel_1 (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → Local_1 K x O = Local_1 K x' O

def Generate_1 (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.Regular_1 D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ Local_1 K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def Isomorphic_1 (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), IsFunctionField_1 I x ∧ IsFunctionField_1 J x' ∧ SameModel_1 K x x'

def saturated_prime_presentation_with_generators (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ShafarevichVarieties_2.FiberwisePrimePresentation n I ∧ (∀ f, f ∈ I ↔ IsSaturated_1 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate_1 K n x ψ ∧ SameModel_1 K x ψ

def ideal_degree_and_function_field_generation (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := homogeneous_saturation_and_general_type 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField_1 I x → ∃ (r : ℕ) (ψ : Fin r → R), Generate_1 K 2 x ψ

def linear_forms_subspace_condition (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  saturated_prime_presentation_with_generators n d I ∨ n = 2 ∧ ideal_degree_and_function_field_generation d I

def Count_1 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * cond_1 S) ∧
      ∀ I, linear_forms_subspace_condition n d I → GoodOutside_1 n S I → ∃ J ∈ T, Isomorphic_1 I J

def WeightedPolynomialBound : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, linear_forms_subspace_condition n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ShafarevichVarieties_2.exists_move_with_fiberwise_prime_comap n O I) → ∃ J ∈ s, Isomorphic_1 I J

def shafarevich_variety_condition : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → IntegralProjectiveFamily n d a b I → saturated_prime_presentation_with_generators n d I

end ProjectiveVarieties_1.GeneralTypeCase_1
