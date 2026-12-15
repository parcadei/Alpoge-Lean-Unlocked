import Mathlib
import R.MapCoordinatePoly_M15972

universe u

open scoped TensorProduct

namespace SchemeGeometry_7

namespace PolynomialAlgebraData

section Dimension

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite ι] [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

theorem presentation_dimension_of_surjective :
    (lift_submersive_presentation hsurj P).dimension = P.dimension := by
  have hu : Nat.card Unit = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_unit]
  have h1 : Nat.card (Unit ⊕ ι) = Nat.card ι + 1 := by
    rw [Nat.card_sum, hu]
    omega
  have h2 : Nat.card (Unit ⊕ σ) = Nat.card σ + 1 := by
    rw [Nat.card_sum, hu]
    omega
  show Nat.card (Unit ⊕ ι) - Nat.card (Unit ⊕ σ) = Nat.card ι - Nat.card σ
  rw [h1, h2]
  omega

theorem exists_submersive_presentation_same_dimension
    [Algebra S B] [IsScalarTower S R B] :
    ∃ Q : Algebra.SubmersivePresentation S (polynomial_carrier hsurj P) (Unit ⊕ ι) (Unit ⊕ σ),
      Q.dimension = P.dimension :=
  ⟨lift_submersive_presentation hsurj P, presentation_dimension_of_surjective hsurj P⟩

end Dimension

end PolynomialAlgebraData

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem exists_standard_smooth_algebra (r : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension r R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmoothOfRelativeDimension r S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  have hinst : Algebra.IsStandardSmoothOfRelativeDimension r R B := ‹_›
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := hinst.out
  have : Finite ι := hι
  have : Finite σ := hσ
  refine ⟨PolynomialAlgebraData.polynomial_carrier hsurj P, inferInstance, inferInstance,
    PolynomialAlgebraData.local_ideal_lift hsurj P, ?_,
    PolynomialAlgebraData.local_ideal_lift_surjective hsurj P,
    PolynomialAlgebraData.tensor_carrier_equiv hsurj P,
    PolynomialAlgebraData.base_change_one_tmul hsurj P⟩
  exact ⟨⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance,
    PolynomialAlgebraData.lift_submersive_presentation hsurj P,
    (PolynomialAlgebraData.presentation_dimension_of_surjective hsurj P).trans hdim⟩⟩

end Statement

end SchemeGeometry_7
