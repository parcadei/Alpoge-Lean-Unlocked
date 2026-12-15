import P.FgAdjoinAndIsTranscendenceBasis_M03104
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuativeIdealConditionHolds_M02182
import P.UniformRingBound_M13554
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.power_series_evaluation_condition
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (SeparatedWeightBounds)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : transform_compatible n F}
variable {H : WeightedLieBasis n l} {μ : Fin l → ℤ}
def matrix_valuation_condition_8 : Prop := RankedValueSpace.weighted_basis_bound_spec (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → PairedRepresentationBounds H O.toSubring ∧ ∀ A A' : transform_compatible n F, SurjectiveParabolicLieEndomorphism H.L A → A * A' = 1 →
    GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H μ 1 * A') → GeneratedFunctionAlgebra O (A * IsScaledOrthogonalProjection F H (-μ) 1 * A') →
    ∃ m m', SurjectiveParabolicLieEndomorphism H.L m' ∧ m' * m = 1 ∧ m' ∈ HomogeneousMonomialCircuit H F (homogeneous_pullback_vanishing ⊤ μ) ∧ GeneratedFunctionAlgebra O (A * m) ∧ GeneratedFunctionAlgebra O (m' * A')
theorem bounded_analytic_chart_condition : matrix_valuation_condition_8 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := valuative_ideal_condition_holds n l H σ
  obtain ⟨c', h'⟩ := binary_lie_comparison_property.uniform_ring_bound σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := binary_lie_comparison_property.exists_mul_eq_one_of_is_unit (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toPairedRepresentationBounds, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact parabolic_conjugation_integrality γ w a e (canonical_order_change_frame (γ.map O.toSubring.subtype).two ▸ hk) (GeneratedFunctionAlgebra.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end finite_scale_index.period_coordinate_list.power_series_evaluation_condition
