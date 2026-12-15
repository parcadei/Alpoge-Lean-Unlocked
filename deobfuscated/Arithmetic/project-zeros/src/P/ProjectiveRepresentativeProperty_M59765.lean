module
public import P.UniformTestBounds_M33961
public import P.ExistsAnalyticInverseAdd_M70407

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem projective_representative_property : (projective_point_representative (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem projective_representative_coe (a : K) : (projective_point_representative (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem projective_representative_infty : projective_point_representative (K := K) OnePoint.infty = exists_uniform_distance_coefficient special_linear_element elementary_sl_matrix 1 := by
  apply Subtype.ext
  rw [projective_representative_property]
  change _ = (special_linear_element (1 : K)).1 * (elementary_sl_matrix (-1⁻¹ : K)).1 * (special_linear_element (1 : K)).1
  simp [special_linear_element, elementary_sl_matrix]

theorem representative_inv_mul_lower_left (g : SpecialLinearGroup (Fin 2) K) : ((projective_point_representative (tangent_minor_cross_identity (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show tangent_minor_cross_identity (g 0 0) (g 1 0) = OnePoint.infty by simp [tangent_minor_cross_identity, h]]
    simp [projective_representative_property, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show tangent_minor_cross_identity (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [tangent_minor_cross_identity, h]]
    simp [projective_representative_coe, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem exists_matrix_with_projective_columns {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, tangent_minor_cross_identity (g 0 0) (g 1 0) = s ∧ tangent_minor_cross_identity (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [tangent_minor_cross_identity], by simp [tangent_minor_cross_identity]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨special_linear_element a, by simp [tangent_minor_cross_identity, special_linear_element], by simp [tangent_minor_cross_identity, special_linear_element]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [tangent_minor_cross_identity]
      · simp [tangent_minor_cross_identity, hab]
        field_simp

theorem unit_action_zero (u : M.toint_102.admissible_endomorphismsˣ) : exists_generic_factorization u (0 : M.F) = 0 := Fin_101.cone_map_zero _ _

theorem unit_action_fixes_subobject {u : M.toint_102.admissible_endomorphismsˣ} {T : M.Sub Unit} (h : Stab u.1 T) : exists_generic_factorization u (Mri_100.algebraic_independent_of_adjoin_eq_top T) = Mri_100.algebraic_independent_of_adjoin_eq_top T :=
  fixed_of_stabilizes_steps fun a => by
    rw [Mri_100.single_step_apply]
    split_ifs
    exacts [le_top, h, (int_102.Sub.transform_submodule_bot _).le]

theorem compatible_pair_unit_action (u : M.toint_102.admissible_endomorphismsˣ) {x x' : M.F} (h : Mri_100.compatible_ring_filtrations x x') : Mri_100.compatible_ring_filtrations (exists_generic_factorization u x) (exists_generic_factorization u x') := by
  unfold Mri_100.compatible_ring_filtrations at h ⊢
  rw [← generic_factorization_add, h, unit_action_zero]

theorem filtration_pair_compatible_unit_action {u : M.toint_102.admissible_endomorphismsˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : Mri_100.filtration_pair_compatible_1 x x' T) : Mri_100.filtration_pair_compatible_1 (exists_generic_factorization u x) (exists_generic_factorization u x') T := by
  unfold Mri_100.filtration_pair_compatible_1 at h ⊢
  rw [← unit_action_fixes_subobject hT, factorization_preserves_bilinear_form, factorization_preserves_bilinear_form]
  exact h
end Ari_102.PrimeLocalAnalysis
