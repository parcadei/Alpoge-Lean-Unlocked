module

public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem forall_mem_map_of_forall_mem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), P (Function.invFun (exists_intermediate_field_with_indep_generators p) w) := by
  simpa [inv_fun_apply_projective_lift] using h

theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) (s) : real_place_factor p C z s = real_place_factor p C z' s :=
  finite_point_modification_congr p _ _ _ _ (forall_mem_map_of_forall_mem h)

theorem sum_pairing_le_place_factor (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  simpa [real_place_factor, inv_fun_apply_projective_lift] using sum_pairing_le_modified_pairing p (C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
    (fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators p) w)) (exists_intermediate_field_with_indep_generators p s) u

theorem real_place_factor_empty (z : OnePoint (ZMod p) → M.F) (s) : real_place_factor p ∅ z s = 0 :=
  (finite_point_modification_congr p _ _ (fun _ => 0) _ (by simp)).trans (finite_point_modification_zero p _ _)

theorem real_place_factor_single_support {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    real_place_factor p C z s = z a := by
  rw [real_place_factor, finite_point_modification_stable p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    filtration_modification_singleton, inv_fun_apply_projective_lift]
  simpa [inv_fun_apply_projective_lift] using h0

private theorem weighted_condition_finite_modification_1 {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') {N : Finset (OnePoint (padic_matrix_set_transform p))}
    {y : OnePoint (padic_matrix_set_transform p) → M.F} (hy : ∀ v ∈ N, Mri_100.weighted_witt_matrix_condition n n' (y v)) (t : OnePoint (padic_matrix_set_transform p)) :
    Mri_100.weighted_witt_matrix_condition n n' (finite_point_modification p N y t) ∧ matrix_family_bilinear_form (finite_point_modification p N y t) n = ∑ v ∈ N, matrix_family_bilinear_form (y v) n := by
  have e : ∑ v ∈ N, (matrix_family_bilinear_form (y v) n + matrix_family_bilinear_form (y v) n') = 0 :=
    Finset.sum_eq_zero fun v wed_100 => (hn.filtration_split_iff _).1 (hy v wed_100)
  rw [Finset.sum_add_distrib] at e
  have := bilinear_add_nonpos_of_sum_zero hn (finite_point_modification p N y t)
  have := sum_pairing_le_modified_pairing p N y t n
  have := sum_pairing_le_modified_pairing p N y t n'
  exact ⟨(hn.filtration_split_iff _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ C, Mri_100.weighted_witt_matrix_condition n n' (z v))
include hn hk

theorem real_place_factor_matrix_condition (s) : Mri_100.weighted_witt_matrix_condition n n' (real_place_factor p C z s) :=
  (weighted_condition_finite_modification_1 hn (forall_mem_map_of_forall_mem hk) _).1

theorem real_place_factor_update (c : ℝ≥0) (s) :
    real_place_factor p C (fun v => z v ⊞₂ c • n) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := forall_mem_map_of_forall_mem hk
  set N := C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)
  set y : OnePoint (padic_matrix_set_transform p) → M.F := fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators p) w)
  set η := weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      matrix_family_bilinear_form ((linear_relation_space p N y).exi_113 t) (η.exi_113 t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, matrix_family_bilinear_form (y v) n := by
    rw [finite_fiber_map_eq_modification, weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, matrix_family_bilinear_form_smul_right, (weighted_condition_finite_modification_1 hn hy t).2]
  have hlim := weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing (linear_relation_space p N y) η
  simp only [hip] at hlim
  show finite_point_modification p N (fun w => y w ⊞₂ c • n) (exists_intermediate_field_with_indep_generators p s) = finite_point_modification p N y (exists_intermediate_field_with_indep_generators p s) ⊞₂ _
  rw [← finite_fiber_map_eq_modification, specialization_smul_sum p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    weighted_atlas_transform.TranscendentalParameter.fiber_add _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, finite_fiber_map_eq_modification, weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate]

theorem bilinear_real_place_factor_eq_sum (s) : matrix_family_bilinear_form n (real_place_factor p C z s) = ∑ v ∈ C, matrix_family_bilinear_form n (z v) := by
  simpa [real_place_factor, inv_fun_apply_projective_lift, matrix_family_pairing_comm n] using
    (weighted_condition_finite_modification_1 hn (forall_mem_map_of_forall_mem hk) (exists_intermediate_field_with_indep_generators p s)).2

end Ari_102.PrimeLocalAnalysis
