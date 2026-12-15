module
public import P.DedekindIntegralityCondition_M99136

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
open Polynomial NumberField Height Module w_arith.quadratic_field_conjugate_height_bound.Frame

def polynomial_height_condition_24 : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  translate_polynomial (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def number_field_polynomial_condition_90 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    number_field_polynomial_height (∏ j, (X - C (e j))) ≤ η → point_height (∏ j, (X - C (e j))) 0 ≤ η →
      point_height (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + point_height (∏ j, (X - C (e j))) t)

def number_field_univariate_condition : Prop := root_difference_ratio_height_bound → polynomial_height_condition_24 → number_field_polynomial_condition_90

def number_field_polynomial_condition_16 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def number_field_root_condition_1 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def number_field_polynomial_reduction_2 : Prop :=
  number_field_polynomial_condition_90 → number_field_polynomial_condition_16 → dedekind_integrality_condition_23 → polynomial_and_point_height_base_change → number_field_root_condition_1 → number_field_polynomial_bound_76

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
