import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

namespace polynomial_evaluation_condition_32

theorem sum_valuation_refinement_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem map_ne_zero_and_degree_eq {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Mat_100 fun _ : ι => m + 1) : finrank_adjoin_le_card_of_galois_labels p 1 b = ((∑ l, exists_ring_maps_with_nilpotent_images p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_valuation_refinement_eq_weight]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end polynomial_evaluation_condition_32

theorem polynomial_evaluation_condition_holds_1 : polynomial_evaluation_condition_32 := by
  intro p _ m K ι _ _ _ P d h
  rw [weight_filtration_1, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show finrank_adjoin_le_card_of_galois_labels p 1 b ≤ d
  rw [polynomial_evaluation_condition_32.map_ne_zero_and_degree_eq, div_le_iff₀ hp]
  exact_mod_cast h b hb

end w_arith.FixedDegree_1
