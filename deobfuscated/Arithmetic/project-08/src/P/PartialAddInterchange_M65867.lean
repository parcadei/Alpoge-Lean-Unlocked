module

public import P.DistTranslateScaledSum_M19375

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' m m' x y : X}

theorem HomogeneousEliminationData.partial_add_interchange (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y)
    (homogeneous_relation_matrix : HomogeneousEliminationData m m' x) (my : HomogeneousEliminationData m m' y) (exi_136 : HomogeneousEliminationData m m' n) : (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← HomogeneousEliminationData.indep_pair_reassoc hm (HomogeneousEliminationData.box hm homogeneous_relation_matrix exi_136) my, binary_sum_comm (x ⊞₂ n), ← HomogeneousEliminationData.indep_pair_reassoc hn ny mem_succ_of_bounded_iteration, binary_sum_comm y,
    HomogeneousEliminationData.indep_pair_reassoc hm (HomogeneousEliminationData.box hm homogeneous_relation_matrix my) exi_136]

theorem HomogeneousEliminationData.add_elimination_cancel (hn : n ⊞₂ n' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := (binary_sum_comm _ _).trans hn
  rw [HomogeneousEliminationData.partial_add_interchange hn hn' mem_succ_of_bounded_iteration ny mem_succ_of_bounded_iteration.symm ny.symm (elimination_data_of_sum_eq_zero hn).symm, hn, box_zero_eq_top]

theorem HomogeneousEliminationData.bilinear_form_add_cancel (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y)
    (nm : HomogeneousEliminationData n n' m) (homogeneous_relation_matrix : HomogeneousEliminationData m m' x) (my : HomogeneousEliminationData m m' y) (exi_136 : HomogeneousEliminationData m m' n) :
    matrix_family_bilinear_form (x ⊞₂ n) (y ⊞₂ m) = matrix_family_bilinear_form x y + matrix_family_bilinear_form n y + (matrix_family_bilinear_form x m + matrix_family_bilinear_form n m) := by
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite hm my (HomogeneousEliminationData.box hm homogeneous_relation_matrix exi_136), matrix_family_pairing_comm _ y, matrix_family_pairing_comm _ m, HomogeneousEliminationData.pairing_box_add_of_opposite hn mem_succ_of_bounded_iteration ny, HomogeneousEliminationData.pairing_box_add_of_opposite hn mem_succ_of_bounded_iteration nm,
    matrix_family_pairing_comm y, matrix_family_pairing_comm y, matrix_family_pairing_comm m, matrix_family_pairing_comm m]

end Ari_102.MetricCone
