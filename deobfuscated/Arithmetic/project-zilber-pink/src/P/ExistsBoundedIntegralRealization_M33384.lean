module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.Mri_100.compatible_ring_filtrations
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x z : Mri_100 L} (h : compatible_ring_filtrations n n')
include h

theorem witt_matrix_residue_comparison : isi_100 n' = isi_100 n := (norm_pairing_dist_of_sum_eq_zero h).1
theorem exists_bounded_integral_realization (hz : weighted_witt_matrix_condition n n' z) : HomogeneousEliminationData n n' z := h.weighted_condition_iff_elimination.1 hz
theorem weighted_condition_of_is_compl (hz : 0 ≤ matrix_family_bilinear_form z n + matrix_family_bilinear_form z n') : weighted_witt_matrix_condition n n' z :=
  h.weighted_condition_iff_elimination.2 ((h.bilinear_le_adjoint_transform z).antisymm hz)
theorem bilinear_form_eq_neg (hz : weighted_witt_matrix_condition n n' z) : matrix_family_bilinear_form z n' = -matrix_family_bilinear_form z n :=
  eq_neg_of_add_eq_zero_right (h.exists_bounded_integral_realization hz)
theorem pairing_affine_combination (hx : weighted_witt_matrix_condition n n' x) (hz : weighted_witt_matrix_condition n n' z) (t : ℝ≥0) :
    matrix_family_bilinear_form z (x ⊞₂ t • n) = matrix_family_bilinear_form z x + t * matrix_family_bilinear_form z n := by
  rw [(h.smul t).pairing_box_add_of_opposite (h.weighted_matrix_condition_smul_1 hx t) (h.weighted_matrix_condition_smul_1 hz t), matrix_family_bilinear_form_smul_right]
theorem box (hm : compatible_ring_filtrations m m') (h₁ : weighted_witt_matrix_condition n n' m) (h₂ : weighted_witt_matrix_condition n n' m') : compatible_ring_filtrations (m ⊞₂ n) (m' ⊞₂ n') :=
  (orthogonal_sum_compatibility h hm (h.exists_bounded_integral_realization h₁) (h.exists_bounded_integral_realization h₂)).1
theorem weighted_matrix_condition_add (hm : compatible_ring_filtrations m m') (h₁ : weighted_witt_matrix_condition n n' m) (h₂ : weighted_witt_matrix_condition n n' m') (hz : weighted_witt_matrix_condition n n' z)
    (hz' : weighted_witt_matrix_condition m m' z) : weighted_witt_matrix_condition (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).weighted_condition_iff_elimination.2 ((orthogonal_sum_compatibility h hm (h.exists_bounded_integral_realization h₁) (h.exists_bounded_integral_realization h₂)).2 z (h.exists_bounded_integral_realization hz)
    (hm.exists_bounded_integral_realization hz'))
end Ari_102.Mri_100.compatible_ring_filtrations
