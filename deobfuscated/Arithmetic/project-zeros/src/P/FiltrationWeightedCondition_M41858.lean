module
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.BinarySumComm_M19347

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.subspace_bound_condition
open Ari_102 MetricCone

variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_weighted_condition (g : Mri_100 L → Mri_100 L) (hg : Isometry g) (height_bound_scaled_monomial : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F OrthogonalTripotentDecomposition : Mri_100 L} {o h_loc_18639 : ℝ} (h_loc_8599 : Mri_100.compatible_ring_filtrations F OrthogonalTripotentDecomposition) (hy : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition y)
    (hu : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition u) (constantH_1 : g F = F) (definable_irreducible_chart_criterion : matrix_family_bilinear_form y F = 0) (huF : matrix_family_bilinear_form u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (h_loc_99 : matrix_family_bilinear_form y u ≤ matrix_family_bilinear_form u (g y) + h_loc_18639) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * h_loc_18639 + 2 * o * (isi_100 ((y ⊞₂ u) ⊞₂ F) + isi_100 u) := by
  obtain ⟨p, hp⟩ : ∃ p : Mri_100 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have h_loc_6445 : ∀ x, isi_100 (g x) = isi_100 x := fun x => by
    unfold isi_100
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, binary_sum_comm y u, h_loc_8599.independent_sum_assoc hu hy, binary_sum_comm u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, h_loc_8599.independent_sum_assoc hy hu]
  have h_loc_3199 : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, height_bound_scaled_monomial]
  have h_loc_20188 : matrix_family_bilinear_form F (y ⊞₂ u) = 0 := by
    rw [h_loc_8599.pairing_add_of_complementary hy hu, matrix_family_pairing_comm F y, matrix_family_pairing_comm F u, definable_irreducible_chart_criterion, huF]; ring
  have hp2 : isi_100 p ^ 2 = isi_100 y ^ 2 + isi_100 u ^ 2 + isi_100 F ^ 2 + 2 * matrix_family_bilinear_form y u := by
    rw [hp, norm_add_sq_1 (y ⊞₂ u) F, matrix_family_pairing_comm (y ⊞₂ u) F, h_loc_20188, norm_add_sq_1 y u]; ring
  have hA : matrix_family_bilinear_form (y ⊞₂ F) p = isi_100 y ^ 2 + isi_100 F ^ 2 + matrix_family_bilinear_form y u := by
    rw [e1, ContinuousWeights.pairing_add_self, norm_add_sq_1, matrix_family_pairing_comm (y ⊞₂ F) u, h_loc_8599.pairing_box_add_of_opposite hy hu, definable_irreducible_chart_criterion, huF,
      matrix_family_pairing_comm u y]; ring
  have hB : matrix_family_bilinear_form (g p) (g (y ⊞₂ F)) = matrix_family_bilinear_form (y ⊞₂ F) p := by rw [matrix_family_pairing_comm, pairing_preserved hg h0]
  have hC : matrix_family_bilinear_form (g p) (g (y ⊞₂ F)) - matrix_family_bilinear_form (g p) (y ⊞₂ F) ≤ isi_100 p * o := by
    have h := pairing_sub_le_dist_mul_norm (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [h_loc_6445] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (matrix_norm_nonneg _))
  have hD : matrix_family_bilinear_form (g p) (y ⊞₂ F) + matrix_family_bilinear_form (g p) u ≤ matrix_family_bilinear_form (g p) p := by
    have h := pairing_box_add_of_opposite (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : matrix_family_bilinear_form u (g y) + matrix_family_bilinear_form u (g (u ⊞₂ F)) ≤ matrix_family_bilinear_form u (g p) := by
    rw [h_loc_3199]; exact pairing_box_add_of_opposite _ _ _
  have hF : matrix_family_bilinear_form u (u ⊞₂ F) - matrix_family_bilinear_form u (g (u ⊞₂ F)) ≤ isi_100 u * o := by
    have h := pairing_sub_le_dist_mul_norm u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (matrix_norm_nonneg _))
  have hG : matrix_family_bilinear_form u (u ⊞₂ F) = isi_100 u ^ 2 := by rw [ContinuousWeights.pairing_add_self, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * isi_100 p ^ 2 - 2 * matrix_family_bilinear_form (g p) p := by
    rw [dist_sq_eq_symm_integral, h_loc_6445, matrix_family_pairing_comm]; ring
  have hcu : matrix_family_bilinear_form (g p) u = matrix_family_bilinear_form u (g p) := matrix_family_pairing_comm _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, h_loc_99]

theorem isometry_filtration_estimate (g : Mri_100 L → Mri_100 L) (hg : Isometry g) (height_bound_scaled_monomial : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F OrthogonalTripotentDecomposition a scale_by_seven_fifths C extension_submodule_1 h_arg_1003 h_mem_2403 h_arg_8655 : Mri_100 L} {h_loc_16831 κ H υ : ℝ} (h_loc_8599 : Mri_100.compatible_ring_filtrations F OrthogonalTripotentDecomposition)
    (hy : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition y) (hu : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition u) (constantH_1 : g F = F)
    (h_le_169 : Mri_100.compatible_ring_filtrations h_mem_2403 h_arg_8655) (h_loc_10245 : Mri_100.weighted_witt_matrix_condition h_mem_2403 h_arg_8655 ((y ⊞₂ u) ⊞₂ F)) (h_arg_8794 : Mri_100.weighted_witt_matrix_condition h_mem_2403 h_arg_8655 scale_by_seven_fifths)
    (h_loc_19758 : dist (g a ⊞₂ h_mem_2403) (scale_by_seven_fifths ⊞₂ h_mem_2403) ≤ h_loc_16831) (hC : scale_by_seven_fifths ⊞₂ C = extension_submodule_1 ⊞₂ F) (h_le_6571 : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition extension_submodule_1)
    (h_loc_5187 : Mri_100.compatible_ring_filtrations extension_submodule_1 h_arg_1003) (h1 : 0 ≤ matrix_family_bilinear_form F a) (h2 : 0 ≤ matrix_family_bilinear_form y C) (h3 : 0 ≤ matrix_family_bilinear_form u C) (h4 : 0 ≤ matrix_family_bilinear_form u h_arg_1003)
    (h5 : 0 ≤ matrix_family_bilinear_form F h_arg_1003) (definable_irreducible_chart_criterion : matrix_family_bilinear_form y F ≤ 0) (huF : matrix_family_bilinear_form u F ≤ 0) (hκ : isi_100 F ^ 2 - κ ≤ matrix_family_bilinear_form F C) (hH : -H ≤ matrix_family_bilinear_form y h_arg_1003) (h_mem_539 : υ ≤ matrix_family_bilinear_form u a) :
    matrix_family_bilinear_form y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * isi_100 a +
      h_loc_16831 * isi_100 ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : Mri_100 L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at h_loc_10245 ⊢
  have h_loc_6445 : ∀ x, isi_100 (g x) = isi_100 x := fun x => by
    unfold isi_100
    rw [← hg.dist_eq x 0, h0]
  have hpk : Mri_100.weighted_witt_matrix_condition F OrthogonalTripotentDecomposition p := by rw [hp]; exact h_loc_8599.weighted_matrix_condition_add_2 (h_loc_8599.weighted_matrix_condition_add_2 hy hu) h_loc_8599.weighted_matrix_condition_self
  have s1 : matrix_family_bilinear_form a y + matrix_family_bilinear_form a u ≤ matrix_family_bilinear_form a p := by
    have h := pairing_box_add_of_opposite a y u
    have h' := pairing_box_add_of_opposite a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ matrix_family_bilinear_form a F := by rw [matrix_family_pairing_comm]; exact h1
    linarith
  have s2 : matrix_family_bilinear_form a p = matrix_family_bilinear_form (g a) (g p) := (pairing_preserved hg h0 a p).symm
  have mul_vec_eq_zero_of_det_ne_zero : matrix_family_bilinear_form (g a) (g p) - matrix_family_bilinear_form (g a) p ≤ dist p (g p) * isi_100 a := by
    have h := pairing_sub_le_dist_mul_norm (g a) (g p) p
    rw [h_loc_6445, dist_comm] at h
    linarith [mul_comm (isi_100 a) (dist p (g p))]
  have determinant_product_equations_of_pos : matrix_family_bilinear_form p (g a) ≤ matrix_family_bilinear_form p scale_by_seven_fifths + h_loc_16831 * isi_100 p := by
    have h := pairing_box_add_of_opposite p (g a) h_mem_2403
    have h' := pairing_sub_le_dist_mul_norm p (g a ⊞₂ h_mem_2403) (scale_by_seven_fifths ⊞₂ h_mem_2403)
    have h'' := h_le_169.pairing_box_add_of_opposite h_arg_8794 h_loc_10245
    have h_loc_2751 := mul_le_mul_of_nonneg_left h_loc_19758 (matrix_norm_nonneg p)
    linarith [mul_comm (isi_100 p) h_loc_16831]
  have det_102 : matrix_family_bilinear_form p scale_by_seven_fifths + matrix_family_bilinear_form p C ≤ matrix_family_bilinear_form p extension_submodule_1 + matrix_family_bilinear_form p F := by
    have h := pairing_box_add_of_opposite p scale_by_seven_fifths C
    rw [hC, h_loc_8599.pairing_box_add_of_opposite h_le_6571 hpk] at h
    exact h
  have dominates_ackermann_of_graded_generators := h_loc_5187.bilinear_le_adjoint_transform p
  have inv_seven_mem_valuation_subring : matrix_family_bilinear_form p F ≤ isi_100 F ^ 2 := by
    have h : matrix_family_bilinear_form F p = isi_100 F ^ 2 + matrix_family_bilinear_form F (y ⊞₂ u) := by
      rw [hp, binary_sum_comm (y ⊞₂ u) F, ContinuousWeights.pairing_add_self]
    rw [h_loc_8599.pairing_add_of_complementary hy hu, matrix_family_pairing_comm F y, matrix_family_pairing_comm F u] at h
    rw [matrix_family_pairing_comm]; linarith
  have h_loc_5823 : isi_100 F ^ 2 - κ ≤ matrix_family_bilinear_form p C := by
    have h := pairing_box_add_of_opposite C (y ⊞₂ u) F
    have h' := pairing_box_add_of_opposite C y u
    rw [← hp] at h
    linarith [matrix_family_pairing_comm C y, matrix_family_pairing_comm C u, matrix_family_pairing_comm C F, matrix_family_pairing_comm C p]
  have h_loc_2295 : -H ≤ matrix_family_bilinear_form p h_arg_1003 := by
    have h := pairing_box_add_of_opposite h_arg_1003 (y ⊞₂ u) F
    have h' := pairing_box_add_of_opposite h_arg_1003 y u
    rw [← hp] at h
    linarith [matrix_family_pairing_comm h_arg_1003 y, matrix_family_pairing_comm h_arg_1003 u, matrix_family_pairing_comm h_arg_1003 F, matrix_family_pairing_comm h_arg_1003 p]
  have c1 : matrix_family_bilinear_form a y = matrix_family_bilinear_form y a := matrix_family_pairing_comm _ _
  have c2 : matrix_family_bilinear_form a u = matrix_family_bilinear_form u a := matrix_family_pairing_comm _ _
  have curve_point_vanishing_of_fiber_hypotheses : matrix_family_bilinear_form (g a) p = matrix_family_bilinear_form p (g a) := matrix_family_pairing_comm _ _
  linarith

end com_125.Field.subspace_bound_condition
