import Mathlib
import R.AlgebraMapEqEquivAeval_M51935

universe u

namespace SchemeGeometry_7

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev polynomial_family_of_variable_assignment [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    polynomial_family_type_2 f :=
  polynomial_presentation_equiv f (selected_column_matrix f v).det

abbrev polynomial_system_data [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (polynomial_family_of_variable_assignment f v)

theorem is_unit_system_denominator [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v) (polynomial_family_of_variable_assignment f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (polynomial_family_of_variable_assignment f v)) (polynomial_system_data f v)
    ⟨polynomial_family_of_variable_assignment f v, Submonoid.mem_powers _⟩

theorem is_unit_map_jacobian [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    IsUnit (algebraMap (polynomial_family_type_2 f) (polynomial_system_data f v)
      (polynomial_presubmersive_presentation f v wed_100).jacobian) := by
  rw [presentation_jacobian_det, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (is_unit_system_denominator f v)

private def polynomial_system_presentation_1 [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (polynomial_family_type_2 f) (polynomial_system_data f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := polynomial_system_data f v) (r := polynomial_family_of_variable_assignment f v)

private def polynomial_system_presentation [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (polynomial_system_data f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (polynomial_system_presentation_1 f v).toPreSubmersivePresentation
    (polynomial_presubmersive_presentation f v wed_100)

private theorem is_unit_system_jacobian [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    IsUnit (polynomial_system_presentation f v wed_100).jacobian := by
  rw [polynomial_system_presentation,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (is_unit_map_jacobian f v wed_100).mul (polynomial_system_presentation_1 f v).jacobian_isUnit

private def composite_polynomial_system_presentation [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (polynomial_system_data f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := polynomial_system_presentation f v wed_100
      jacobian_isUnit := is_unit_system_jacobian f v wed_100 }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem standard_smooth_polynomial_system [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (polynomial_system_data f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨composite_polynomial_system_presentation f v wed_100⟩⟩

theorem standard_smooth_of_card_eq [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (polynomial_system_data f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    composite_polynomial_system_presentation f v wed_100, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem standard_smooth_polynomial_system_1 [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (polynomial_system_data f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (polynomial_system_data f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)))
  rw [h]
  exact standard_smooth_polynomial_system f v wed_100

theorem standard_smooth_polynomial_system_2
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (wed_100 : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (polynomial_system_data f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (polynomial_system_data f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (polynomial_system_data f v)))
  rw [h]
  exact standard_smooth_of_card_eq f v wed_100 n hn

end

end SchemeGeometry_7
