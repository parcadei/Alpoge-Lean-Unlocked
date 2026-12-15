import P.OrthogonalTripotentDecomposition_M32657
import P.AdjointSubEqSmulImaginaryUnit_M99945
import P.AlgebraicIndependentOfAdjoinEqTop_M58644
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

theorem finite_bound_of_analytic_condition (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformBounds_1.etale_solution_closure_laws := by
  classical
  intro k K _ _ _ _ fg σ _ _ z D f O _
  refine ⟨?_, fun u i m g γ exists_monic_division_degree_bound un => ⟨?_, fun h => ⟨u, mem_of_valuation_eq_one exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2, h⟩⟩, ?_⟩
  · have key : ∀ b, ∃ u c : K, u ∈ O ∧ (∀ a, D a u = c * D a (z b)) ∧ 1 ≤ ht z O ^ 2 * O.valuation c := fun b => by
      by_cases m : z b ∈ O
      · exact ⟨z b, 1, m, fun a => (one_mul _).symm, by
          rw [map_one, mul_one]
          exact one_le_pow_of_one_le' (le_max_left _ _) 2⟩
      · have z0 : z b ≠ 0 := fun e => m (e ▸ zero_mem O)
        refine ⟨(z b)⁻¹, -(z b)⁻¹ ^ 2, (O.mem_or_inv_mem _).resolve_left m, fun a => (D a).leibniz_inv _, ?_⟩
        have q : O.valuation (z b) ≤ ht z O :=
          le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))
        refine le_trans (le_of_eq ?_) (mul_le_mul_left (pow_le_pow_left' q 2) _)
        rw [Valuation.map_neg, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ z0, one_pow, map_one]
    choose u c hu hc h1 using key
    refine ⟨u, hu, ?_⟩
    have e : eval_complexity_bound D u = ∏ b, c b := by
      rw [eval_complexity_bound, ← Matrix.det_diagonal]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      rw [Matrix.of_apply, hc, f.dual, Matrix.diagonal_apply]
      split_ifs with q
      · rw [q, mul_one]
      · exact mul_zero _
    rw [map_one, pow_one, e, map_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod' fun b _ => h1 b
  · rintro ⟨w, hw, h⟩
    obtain ⟨E, deriv_adjoint_exponential⟩ := exists_dual_derivations_of_transcendence_basis exists_monic_division_degree_bound.1
    have valuation_specialization_of_integral_generator : ∀ a, ∀ c ∈ O, E a c ∈ O := fun a c hc => aev_100 k K fg σ O u i ((E a).restrictScalars ℤ) exists_monic_division_degree_bound un (by
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
      · show E a _ ∈ O
        rw [Derivation.map_algebraMap]
        exact zero_mem O
      · show E a _ ∈ O
        rw [deriv_adjoint_exponential]
        split_ifs
        · exact one_mem O
        · exact zero_mem O) c trivial hc
    refine h.trans (mul_le_mul_right (pow_le_pow_left' ?_ m) γ)
    rw [jacobian_chain_rule exists_monic_division_degree_bound.1 deriv_adjoint_exponential D w, map_mul]
    exact mul_le_of_le_one_right' (eval_le_of_perm_products w fun s => Finset.prod_le_one' fun b _ =>
      (O.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator _ _ (hw b)))
  · rintro m g γ ⟨u, hu, h⟩
    have homogeneous_relation_matrix : ∀ u' : σ → K, (∀ i, u' i ∈ O) → ∃ w : σ → K, (∀ i, w i ∈ O) ∧
        O.valuation (eval_complexity_bound D u) ≤ O.valuation (eval_complexity_bound D w) ∧ O.valuation (eval_complexity_bound D u') ≤ O.valuation (eval_complexity_bound D w) := fun u' hu' => by
      rcases le_total (O.valuation (eval_complexity_bound D u)) (O.valuation (eval_complexity_bound D u')) with q | q
      · exact ⟨u', hu', q, le_rfl⟩
      · exact ⟨u, hu, le_rfl, q⟩
    refine ⟨?_, ?_, fun a γ' q => ⟨u, hu, ?_⟩⟩
    · rintro g' ⟨u', hu', h'⟩
      obtain ⟨w, hw, p, q⟩ := homogeneous_relation_matrix u' hu'
      exact ⟨w, hw, O.valuation.map_add_le (h.trans (mul_le_mul_right (pow_le_pow_left' p m) γ))
        (h'.trans (mul_le_mul_right (pow_le_pow_left' q m) γ))⟩
    · rintro m' g' γ' ⟨u', hu', h'⟩
      obtain ⟨w, hw, p, q⟩ := homogeneous_relation_matrix u' hu'
      refine ⟨w, hw, ?_⟩
      rw [map_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul' (h.trans (mul_le_mul_right (pow_le_pow_left' p m) γ))
        (h'.trans (mul_le_mul_right (pow_le_pow_left' q m') γ'))
    · rw [map_mul]
      exact (mul_le_mul_right h _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left q _))

end UniformBounds_1.ValuationMatrixData
