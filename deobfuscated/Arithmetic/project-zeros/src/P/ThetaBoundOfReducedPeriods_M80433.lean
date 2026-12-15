module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856
public import P.ShiftedStepApply_M82159

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem theta_bound_of_reduced_periods :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
      (∀ (p : R.supp) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
          R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ GeneratedFunctionAlgebra.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro GeneratedFunctionAlgebra R hx
  exact ⟨fun p b τ u => sieve_count_bound.support_polynomial_sum R hx p b τ u,
    fun p hp b τ u => sieve_count_bound.support_polynomial_sum_at_base R hx p hp b τ u⟩

end ExtendedRiemannHypothesis_1.GaloisAction_2
