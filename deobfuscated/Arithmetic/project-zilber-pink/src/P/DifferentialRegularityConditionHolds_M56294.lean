import Mathlib
import P.ProjCompSmulAdd_M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ}

private lemma exists_sym_entry (i j : Fin g) : ∃ p : right_index_finset g, ∀ y : invariant_forms_submodule g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def invariant_form_left_matrix (y : invariant_forms_submodule g) : Matrix (coordinate_linear_map_2 g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def invariant_form_right_matrix (y : invariant_forms_submodule g) : Matrix (coordinate_linear_map_2 g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma fderiv_real_coordinate (p : right_index_finset g) (v u : invariant_forms_submodule g) :
    fderiv ℝ (fun y : invariant_forms_submodule g => (y p).re) v u = (u p).re := by
  have h : (fun y : invariant_forms_submodule g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma fderiv_imaginary_coordinate (p : right_index_finset g) (v u : invariant_forms_submodule g) :
    fderiv ℝ (fun y : invariant_forms_submodule g => (y p).im) v u = (u p).im := by
  have h : (fun y : invariant_forms_submodule g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analytic_on_nhd_real_coordinate (p : right_index_finset g) (s : Set (invariant_forms_submodule g)) :
    AnalyticOnNhd ℝ (fun y : invariant_forms_submodule g => (y p).re) s := by
  have h : (fun y : invariant_forms_submodule g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analytic_on_nhd_imaginary_coordinate (p : right_index_finset g) (s : Set (invariant_forms_submodule g)) :
    AnalyticOnNhd ℝ (fun y : invariant_forms_submodule g => (y p).im) s := by
  have h : (fun y : invariant_forms_submodule g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma matrix_analytic_on_first_block (s : Set (invariant_forms_submodule g)) : matrix_analytic_on ℝ (invariant_form_left_matrix (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simpa [invariant_form_left_matrix, hp] using analytic_on_nhd_real_coordinate p s
  · simpa [invariant_form_left_matrix] using analyticOnNhd_const

private lemma matrix_analytic_on_second_block (s : Set (invariant_forms_submodule g)) : matrix_analytic_on ℝ (invariant_form_right_matrix (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simpa [invariant_form_right_matrix, hp] using analytic_on_nhd_imaginary_coordinate p s
  · simpa [invariant_form_right_matrix] using analyticOnNhd_const

private lemma directional_derivative_real_block (v u : invariant_forms_submodule g) :
    matrix_directional_derivative ℝ invariant_form_left_matrix v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simp [matrix_directional_derivative, invariant_form_left_matrix, hp, fderiv_real_coordinate]
  · simp [matrix_directional_derivative, invariant_form_left_matrix]

private lemma directional_derivative_imaginary_block (v u : invariant_forms_submodule g) :
    matrix_directional_derivative ℝ invariant_form_right_matrix v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simp [matrix_directional_derivative, invariant_form_right_matrix, hp, fderiv_imaginary_coordinate]
  · simp [matrix_directional_derivative, invariant_form_right_matrix]

private lemma directional_derivative_congr_2 {m n : Type} {F G : invariant_forms_submodule g → Matrix m n ℝ} {v : invariant_forms_submodule g} (h : F =ᶠ[𝓝 v] G)
    (u : invariant_forms_submodule g) : matrix_directional_derivative ℝ F v u = matrix_directional_derivative ℝ G v u := by
  ext i j
  simp only [matrix_directional_derivative, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma matrix_directional_derivative_neg {m n : Type} (F : invariant_forms_submodule g → Matrix m n ℝ) (v u : invariant_forms_submodule g) :
    matrix_directional_derivative ℝ (fun y => -F y) v u = -matrix_directional_derivative ℝ F v u := by
  ext i j
  simp only [matrix_directional_derivative, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma directional_derivative_const {m n : Type} (c : Matrix m n ℝ) (v u : invariant_forms_submodule g) :
    matrix_directional_derivative ℝ (fun _ : invariant_forms_submodule g => c) v u = 0 := by
  ext i j
  simp [matrix_directional_derivative]

private lemma stacked_period_real_part (y : invariant_forms_submodule g) : (fromRows (sym y) (1 : WittCoordinateLift g)).map re = invariant_form_left_matrix y := by
  ext i j
  rcases i with i | i <;> simp [invariant_form_left_matrix, one_apply, apply_ite]

private lemma stacked_period_imaginary_part (y : invariant_forms_submodule g) : (fromRows (sym y) (1 : WittCoordinateLift g)).map im = invariant_form_right_matrix y := by
  ext i j
  rcases i with i | i <;> simp [invariant_form_right_matrix, one_apply, apply_ite]

private lemma real_part_real_matrix_mul {m n : Type} [Fintype m] (J : Matrix (coordinate_linear_map_2 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma imaginary_part_real_matrix_mul {m n : Type} [Fintype m] (J : Matrix (coordinate_linear_map_2 g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma complex_structure_action_on_blocks (y : invariant_forms_submodule g) (J : upper_half_plane_relation g ℝ) (h : is_compatible_complex_structure_1 (sym y) J) :
    J * invariant_form_left_matrix y = -invariant_form_right_matrix y ∧ J * invariant_form_right_matrix y = invariant_form_left_matrix y := by
  have twisted_real_part_cosine_bound := congrArg (fun M => M.map re) h
  have has_fderiv_at_im_of_has_deriv_at := congrArg (fun M => M.map im) h
  simp only [real_part_real_matrix_mul, imaginary_part_real_matrix_mul, stacked_period_real_part, stacked_period_imaginary_part] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  constructor
  · rw [twisted_real_part_cosine_bound]; ext i j; simp [← stacked_period_imaginary_part]
  · rw [has_fderiv_at_im_of_has_deriv_at]; ext i j; simp [← stacked_period_real_part]

private lemma directional_derivative_eq_neg_imaginary_rows (w : invariant_forms_submodule g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simp [hp]
  · simp

private lemma directional_derivative_eq_real_rows (w : invariant_forms_submodule g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := exists_sym_entry i j
    simp [hp]
  · simp

theorem differential_regularity_condition_holds : differential_condition_of_derivative_bound := by
  intro dedekind_valuation hJ1 complex_real_data g v wed_100 w
  obtain ⟨hopen, h_arg_698, -⟩ := complex_real_data g
  have hnhds : weight_submonoid g ∈ 𝓝 v := hopen.mem_nhds wed_100
  have height_bound_prod := (dedekind_valuation ℝ (invariant_forms_submodule g) (weight_submonoid g)).1
  have h_loc_13490 : ∀ u, matrix_directional_derivative ℝ (fun y => lift_paired_indices y * invariant_form_left_matrix y) v u =
      matrix_directional_derivative ℝ lift_paired_indices v u * invariant_form_left_matrix v + lift_paired_indices v * matrix_directional_derivative ℝ invariant_form_left_matrix v u := fun u =>
    (height_bound_prod (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) (Fin g) lift_paired_indices invariant_form_left_matrix h_arg_698 (matrix_analytic_on_first_block _)).2 v wed_100 u
  have h_loc_9428 : ∀ u, matrix_directional_derivative ℝ (fun y => lift_paired_indices y * invariant_form_right_matrix y) v u =
      matrix_directional_derivative ℝ lift_paired_indices v u * invariant_form_right_matrix v + lift_paired_indices v * matrix_directional_derivative ℝ invariant_form_right_matrix v u := fun u =>
    (height_bound_prod (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) (Fin g) lift_paired_indices invariant_form_right_matrix h_arg_698 (matrix_analytic_on_second_block _)).2 v wed_100 u
  have h_loc_901 : matrix_directional_derivative ℝ (fun y => lift_paired_indices y * lift_paired_indices y) v w = matrix_directional_derivative ℝ lift_paired_indices v w * lift_paired_indices v + lift_paired_indices v * matrix_directional_derivative ℝ lift_paired_indices v w :=
    (height_bound_prod (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) lift_paired_indices lift_paired_indices h_arg_698 h_arg_698).2 v wed_100 w
  have h_loc_16563 : (fun y => lift_paired_indices y * invariant_form_left_matrix y) =ᶠ[𝓝 v] fun y => -invariant_form_right_matrix y :=
    Filter.mem_of_superset hnhds fun y hy => (complex_structure_action_on_blocks y (lift_paired_indices y) (hJ1 g (sym y) hy).1).1
  have h_loc_21877 : (fun y => lift_paired_indices y * invariant_form_right_matrix y) =ᶠ[𝓝 v] invariant_form_left_matrix :=
    Filter.mem_of_superset hnhds fun y hy => (complex_structure_action_on_blocks y (lift_paired_indices y) (hJ1 g (sym y) hy).1).2
  have h_loc_4345 : (fun y => lift_paired_indices y * lift_paired_indices y) =ᶠ[𝓝 v] fun _ => (-1 : upper_half_plane_relation g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have eq_on_of_eventually_eq : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = matrix_directional_derivative ℝ lift_paired_indices v u * invariant_form_left_matrix v +
      lift_paired_indices v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_loc_13490 u
    rw [directional_derivative_congr_2 h_loc_16563, matrix_directional_derivative_neg, directional_derivative_imaginary_block, directional_derivative_real_block] at h
    exact h
  have h_loc_8849 : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = matrix_directional_derivative ℝ lift_paired_indices v u * invariant_form_right_matrix v +
      lift_paired_indices v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_loc_9428 u
    rw [directional_derivative_congr_2 h_loc_21877, directional_derivative_imaginary_block, directional_derivative_real_block] at h
    exact h
  have h_le_2654 : lift_paired_indices v * lift_paired_indices v = -1 := (hJ1 g (sym v) wed_100).2.1.1
  have h1 := eq_on_of_eventually_eq w
  have h2 := h_loc_8849 w
  have h3 := eq_on_of_eventually_eq (I • w)
  have h4 := h_loc_8849 (I • w)
  rw [directional_derivative_eq_neg_imaginary_rows, directional_derivative_eq_real_rows] at h3 h4
  set J := lift_paired_indices v
  set D := matrix_directional_derivative ℝ lift_paired_indices v w
  set E := matrix_directional_derivative ℝ lift_paired_indices v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * invariant_form_left_matrix v = 0 := by
    calc (E + J * D) * invariant_form_left_matrix v = E * invariant_form_left_matrix v + J * (D * invariant_form_left_matrix v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, h_le_2654]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * invariant_form_right_matrix v = 0 := by
    calc (E + J * D) * invariant_form_right_matrix v = E * invariant_form_right_matrix v + J * (D * invariant_form_right_matrix v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, h_le_2654]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : WittCoordinateLift g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (real_part_real_matrix_mul (E + J * D) (fromRows (sym v) (1 : WittCoordinateLift g))) i) j
      rw [stacked_period_real_part, kX] at h
      simpa using h
    · have h := congrFun (congrFun (imaginary_part_real_matrix_mul (E + J * D) (fromRows (sym v) (1 : WittCoordinateLift g))) i) j
      rw [stacked_period_imaginary_part, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) wed_100).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← h_loc_901, directional_derivative_congr_2 h_loc_4345, directional_derivative_const]
  simpa [pp, LinearMap.mem_ker] using hD

end SiegelGeometry.holds_for_admissible_forms
