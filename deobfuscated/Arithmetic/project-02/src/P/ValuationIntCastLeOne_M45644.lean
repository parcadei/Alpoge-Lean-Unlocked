import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_int_cast_le_one_11 {k : Type} [Field k] (b : Valuation k ℝ≥0) (n : ℤ) : b n ≤ 1 := intCast_mem b.integer n

theorem polynomial_family_bound_18 : polynomial_witness_of_weight_and_ring := by
  intro k _ b ρ N i T γ hρ hγ h
  let π : Polynomial ℤ := ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C ((N - i) / 2 + 1 + m))
  have local_congruence_of_intertwining : π.Monic := Polynomial.monic_prod_X_sub_C _ _
  have dg : π.natDegree = i := by simp only [π, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  have ev : ∀ l : ℤ, (l : k) ^ i = (π.eval l : ℤ) - ∑ j ∈ Finset.range i, (π.coeff j : k) * (l : k) ^ j := fun l => by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, local_congruence_of_intertwining.coeff_natDegree, dg]
    push_cast
    ring
  simp only [ev, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine b.map_sub_le (b.map_sum_le fun l _ => ?_) (b.map_sum_le fun j hj => ?_)
  · by_cases hl : (N - l).natAbs + l.natAbs < i
    · have : π.eval l = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := (l - ((N - i) / 2 + 1)).toNat) (Finset.mem_range.2 (by omega)) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        omega
      simp [this]
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (valuation_int_cast_le_one_11 b _)).trans ((hγ l).trans (pow_le_pow_of_le_one zero_le hρ (by omega)))
  · rw [← Finset.mul_sum, map_mul]
    exact (mul_le_of_le_one_left' (valuation_int_cast_le_one_11 b _)).trans (h j (Finset.mem_range.1 hj))

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
