import P.NumberFieldMeasureHypothesis_M92620

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 w_arith.AllDegreesForm_1

namespace has_good_reduction_1

private theorem relative_rank_decomposition {T : Closed_1} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_right_1 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.rel_sup_right_1, sup_comm B,
    T.rel_sup_left_of_le le_sup_right]

private theorem of_real_sub_le_rel {T : Closed_1} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relative_rank_decomposition le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.ree_100 le_sup_left
  simpa only [zero, add_zero] using FinitePrimeBounds_1.rel_le_add_rel_sup B S S' (S' ⊔ W)

end has_good_reduction_1

open has_good_reduction_1 in
theorem good_reduction_of_measure (h : number_field_measure_hypothesis) : has_good_reduction_1 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.disjoint_average_norm_dist_bounds ℓ U' ≤ A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') := (A.B.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_right
  have h_le_4889 : A.B.disjoint_average_norm_dist_bounds ℓ U ≤ A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') := (A.B.disjoint_average_norm_dist_bounds ℓ).monotone le_sup_left
  have key := of_real_sub_le_rel (S := A.B.disjoint_average_norm_dist_bounds ℓ U) le hc (Fin_101.subspace_measure_nonneg_1 U') (A.B.scalar_test_bound ℓ a (U ⊔ U') ha)
    (A.B.scalar_test_bound ℓ a U' ha)
  have h_ne_65 : T.rel (A.B.disjoint_average_norm_dist_bounds ℓ (U ⊔ U')) (A.B.disjoint_average_norm_dist_bounds ℓ U ⊔ A.B.disjoint_average_norm_dist_bounds ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_ne_22 : T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (A.B.disjoint_average_norm_dist_bounds ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_monotone_left h_le_4889 _).trans (T.rel_antitone_right_1 _ le_sup_right))
    exact (A.B.scalar_test_bound ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_ne_22, h_ne_65⟩),
    ENNReal.toReal_add h_ne_22 h_ne_65] at key
  rw [Con_101.rel_eq_val_sup_sub, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  exact key

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
