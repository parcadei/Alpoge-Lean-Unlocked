import P.ExistsSubstHomPreservingConstant_M19671
import P.FgAdjoinAndIsTranscendenceBasis_M51270

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntegralPolynomialEvaluation
open MvPolynomial

theorem exists_simple_lie_retract (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.valuation_ring_condition_of_equal_heights := by
  intro k K _ _ _ _ fg σ _ _ ι κ _ _ x y x1 tb e O b ⟨exi_122, mem_valuation_subring, u, i, d, hu⟩
  have o := (exists_monic_division_degree_bound k K fg σ O u i d).1.2
  refine ⟨o, fun τ δ P ⟨p1, p2⟩ => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [specialize_coefficients, coeff_map]
    exact norm_sq_mul_pow_le_sum_of_squares o ((Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)).trans p2.le)
  · obtain ⟨α, m, s⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 fun z : P = 0 =>
      not_isUnit_zero (p1 0 fun α => by simp [z])) fun α => (P.coeff α).totalDegree
    obtain ⟨β, l⟩ := top exists_monic_division_degree_bound fg x1 tb e exi_122 mem_valuation_subring d hu (p := fun α => P.coeff α) p1 (mem_support_iff.1 m)
    have c : (specialize_coefficients y P).coeff β = aeval y (P.coeff β) := coeff_map _ _ _
    rw [← s, p2, ← c] at l
    refine l.trans (Finset.le_sup (f := fun α => O.valuation ((specialize_coefficients y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [z, map_zero] at l
    exact (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) δ).not_ge l

end UniformPoints_1.IntegralPolynomialEvaluation
