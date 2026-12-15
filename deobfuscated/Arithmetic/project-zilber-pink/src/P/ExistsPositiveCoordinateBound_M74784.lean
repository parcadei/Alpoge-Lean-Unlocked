import P.NormKroneckerEqMul_M70687
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.IdealRepresentationCondition_M79009
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
variable {n l p c : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' : transform_compatible n A}
theorem exists_positive_coordinate_bound (h : growth_subalgebra.valuative_ideal_condition) (σ : growth_subalgebra.Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ CoordinateComplexityBounds H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, exists_factorial_unit_threshold_of_std⟩ := σ.standard_determinant_equations
  refine ⟨c + c', by omega, exists_factorial_unit_threshold_of_std _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (exists_factorial_unit_threshold_of_std _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := is_unit_factorial_of_le_1 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (projective_chart_valuation_estimate v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (projective_chart_valuation_estimate v) 1).1 (one_action_witt_lift (Λ := ⊤)).1
  rw [growth_subalgebra.canonical_order_change_frame γ.two] at hk hk₁
  have t : ∀ {δ : transform_compatible n ℤ} {g k : transform_compatible n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (projective_chart_valuation_estimate (is_unit_factorial_map v f)) _).1 (product_field_automorphism_map a f)).unique
    ⟨d, _, growth_subalgebra.canonical_order_change_frame (γ.map f).two ▸ growth_subalgebra.map_matrix_mem_top f γ.two hk, t e⟩
    ⟨d₁, _, growth_subalgebra.canonical_order_change_frame (γ.map f).two ▸ mul_mem (growth_subalgebra.map_matrix_mem_top f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.toPairedRepresentationBounds.exists_right_inverse_mem hk₁
  have : g = k' * k := smul_cancel_of_regular v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem field_ideal_of_valuative_condition (h : growth_subalgebra.valuative_ideal_condition) : matrix_criterion_of_field_specialization := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := exists_positive_coordinate_bound h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.prime_quotient_substitution_relations (is_unit_factorial_of_lt_prime_1 hp hc j) a f').2 ((κ.prime_quotient_substitution_relations (is_unit_factorial_of_lt_prime_1 hp hc j) a f).1 hf)⟩⟩
end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
