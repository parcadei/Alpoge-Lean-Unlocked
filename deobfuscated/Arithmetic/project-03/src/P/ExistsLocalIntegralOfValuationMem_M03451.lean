import P.Core_M97261
import P.ParameterIdentities_M80337
import P.PolynomialExpressionBoundMapOfMonomial_M35008
import P.PadicComplexRealization_M04784
import P.PeriodMatrixCompatibility_M53693
import P.SubstitutionReindex_M10951

namespace PlaneCurveParametrizationData

open int_106 DualLieFrames is_dependent_over_set ComplexArithmetic.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : Equ_100} [NumberField M]
  {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100} {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n)} {θ' : auxiliary_index_type n' → Alg_100}
  {Φ' : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n' ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation n')} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def period_linear_map_condition (Ω : Matrix n n ℂ) (y : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n) : Prop :=
  ∀ φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n, ParameterIdentities Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → auxiliary_index_type n' →ₗ[ℚ] auxiliary_index_type n'}

theorem PeriodComplexStructure_1.matrix_entry_criterion (h : PeriodComplexStructure_1 Ω P J j) (l) : period_linear_map_condition Ω (j l) := fun _ k =>
  LinearMap.ext ((h.polynomial_expression_bound_map_of_monomials h).1 k l)

theorem exists_local_integral_of_valuation_mem (y : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n, N • y a ∈ is_dependent_over_set.NondegenerateAdjointRepresentation n' := by
  obtain ⟨-, b, -, hb⟩ := exists_basis_integral_repr (n := n)
  choose m m0 hm using fun i => IntegralPolynomials_4.exists_local_integral_of_valuation_mem (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem parameter_identities_of_commute (h : Adj_101 Ω) {φ : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n} (k : ∀ y, period_linear_map_condition Ω y → Commute φ y) : ParameterIdentities Ω φ := by
  obtain ⟨P, J, j, t⟩ := exists_period_complex_structure h
  exact (t.polynomial_expression_bound_map_of_monomials t).2 fun l => LinearMap.congr_fun (k _ (t.matrix_entry_criterion l)).eq

end PlaneCurveParametrizationData
