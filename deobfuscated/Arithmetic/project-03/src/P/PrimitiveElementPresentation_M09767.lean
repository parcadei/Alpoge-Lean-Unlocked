module
public import P.ProjectiveImageCriterion_M90199

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
open MvPolynomial w_arith.V.EffectiveForm_1

def eval_nested_mv_polynomial {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def compatible_ring_elements {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def specialization_relation {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ eval_nested_mv_polynomial ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → eval_nested_mv_polynomial ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), compatible_ring_elements ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev polynomial_denominator_data (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev polynomial_localization_map (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* polynomial_denominator_data W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (polynomial_denominator_data W den)).comp (Ideal.Quotient.mk _)

def fraction_polynomial_eval {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* polynomial_denominator_data W den :=
  eval₂Hom ((polynomial_localization_map W den).comp (Polynomial.C.comp C)) fun l =>
    polynomial_localization_map W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure PrimitiveElementPresentation {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  eval_mem_ideal : W.eval₂ (aeval base).toRingHom P ∈ J
  den_mul_var_sub_num_mem : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  eval_eq_zero_of_mem : ∀ F ∈ J, fraction_polynomial_eval W den num F = 0
  map_base_eq_const : ∀ j, fraction_polynomial_eval W den num (base j) = polynomial_localization_map W den (Polynomial.C (X j))
  map_generator_eq_var : fraction_polynomial_eval W den num P = polynomial_localization_map W den Polynomial.X

end Loc
end w_arith.number_field_absolute_value_condition_33.PolynomialIntegrality
