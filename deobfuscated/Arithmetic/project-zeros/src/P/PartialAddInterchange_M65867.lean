module

public import P.DistTranslateScaledSum_M19375

@[expose] public section


open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' m m' x y : X}

private theorem add_right_comm_of_elimination (hn : n ⊞₂ n' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [binary_sum_comm (x ⊞₂ n) y, ← HomogeneousEliminationData.indep_pair_reassoc hn ny mem_succ_of_bounded_iteration, binary_sum_comm y x]

theorem HomogeneousEliminationData.partial_add_interchange (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y)
    (homogeneous_relation_matrix : HomogeneousEliminationData m m' x) (my : HomogeneousEliminationData m m' y) (exi_136 : HomogeneousEliminationData m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← HomogeneousEliminationData.indep_pair_reassoc hm (HomogeneousEliminationData.box hm homogeneous_relation_matrix exi_136) my, add_right_comm_of_elimination hn mem_succ_of_bounded_iteration ny,
    HomogeneousEliminationData.indep_pair_reassoc hm (HomogeneousEliminationData.box hm homogeneous_relation_matrix my) exi_136]

theorem HomogeneousEliminationData.add_elimination_cancel (hn : n ⊞₂ n' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [binary_sum_comm]
  have exists_factorial_unit_bound : HomogeneousEliminationData n' n n := (elimination_data_of_sum_eq_zero hn).symm
  rw [← HomogeneousEliminationData.indep_pair_reassoc hn' (HomogeneousEliminationData.box hn' mem_succ_of_bounded_iteration.symm exists_factorial_unit_bound) ny.symm, add_right_comm_of_elimination hn mem_succ_of_bounded_iteration ny,
    HomogeneousEliminationData.presentation_support_restriction hn (HomogeneousEliminationData.box hn mem_succ_of_bounded_iteration ny)]

theorem HomogeneousEliminationData.bilinear_form_add_cancel (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (mem_succ_of_bounded_iteration : HomogeneousEliminationData n n' x) (ny : HomogeneousEliminationData n n' y)
    (nm : HomogeneousEliminationData n n' m) (homogeneous_relation_matrix : HomogeneousEliminationData m m' x) (my : HomogeneousEliminationData m m' y) (exi_136 : HomogeneousEliminationData m m' n) :
    matrix_family_bilinear_form (x ⊞₂ n) (y ⊞₂ m) = matrix_family_bilinear_form x y + matrix_family_bilinear_form n y + (matrix_family_bilinear_form x m + matrix_family_bilinear_form n m) := by
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite hm my (HomogeneousEliminationData.box hm homogeneous_relation_matrix exi_136), matrix_family_pairing_comm (x ⊞₂ n) y, matrix_family_pairing_comm (x ⊞₂ n) m,
    HomogeneousEliminationData.pairing_box_add_of_opposite hn mem_succ_of_bounded_iteration ny, HomogeneousEliminationData.pairing_box_add_of_opposite hn mem_succ_of_bounded_iteration nm, matrix_family_pairing_comm y x, matrix_family_pairing_comm y n, matrix_family_pairing_comm m x, matrix_family_pairing_comm m n]

end Ari_102.MetricCone
