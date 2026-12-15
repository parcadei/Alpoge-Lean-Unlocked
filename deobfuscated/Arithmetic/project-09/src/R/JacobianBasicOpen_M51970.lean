import Mathlib
import R.AlgebraMapEqEquivAeval_M51935
import R.StandardSmoothPolynomialSystem_M81682

universe u

namespace SchemeGeometry_7

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem smooth_polynomial_system_spec [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (polynomial_system_data f v) :=
    standard_smooth_polynomial_system f v wed_100
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (polynomial_system_data f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem smooth_of_relative_dimension_of_jacobian [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (standard_smooth_polynomial_system_2 f v wed_100 n hn)

theorem polynomial_system_localization_spec
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)))) := by
  have : IsLocalization.Away (polynomial_family_of_variable_assignment f v) (polynomial_system_data f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (polynomial_family_of_variable_assignment f v) ..

instance polynomial_system_open_immersion
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)))) :=
  polynomial_system_localization_spec f v

theorem jacobian_basic_open
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)))).base =
      (PrimeSpectrum.basicOpen (polynomial_family_of_variable_assignment f v) : Set (PrimeSpectrum (polynomial_family_type_2 f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := polynomial_family_type_2 f)
    (polynomial_system_data f v) (polynomial_family_of_variable_assignment f v)
  exact h

theorem polynomial_system_opens_range
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)))).opensRange =
      PrimeSpectrum.basicOpen (polynomial_family_of_variable_assignment f v) := by
  apply TopologicalSpace.Opens.ext
  exact jacobian_basic_open f v

theorem polynomial_system_algebra_map
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)) =
      (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)).comp
        (algebraMap (MvPolynomial τ R) (polynomial_family_type_2 f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (polynomial_family_type_2 f) (polynomial_system_data f v)

theorem polynomial_system_spec_comp
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (polynomial_system_data f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (polynomial_family_type_2 f))) := by
  rw [polynomial_system_algebra_map f v, CommRingCat.ofHom_comp, Spec.map_comp]

end SchemeGeometry_7
