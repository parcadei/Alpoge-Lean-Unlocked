import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2

namespace normalized_index_sum

private theorem relation_weight_eq {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end normalized_index_sum

open normalized_index_sum in
theorem index_sum_normalized : normalized_index_sum := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [relation_weight_eq]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end w_arith.FixedDegree_1
