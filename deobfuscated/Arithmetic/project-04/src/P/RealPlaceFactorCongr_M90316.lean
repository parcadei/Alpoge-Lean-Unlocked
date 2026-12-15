module

public import P.AdjointRelationOfTraceSqEq_M13756

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem frame_inv_fun_apply (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v
theorem forall_mem_map_of_forall_mem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), P (Function.invFun (exists_intermediate_field_with_indep_generators p) w) := fun w hw => by
  obtain ⟨v, wed_100, rfl⟩ := Finset.mem_map.1 hw
  rw [frame_inv_fun_apply]
  exact h v wed_100
theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) (s) : real_place_factor p C z s = real_place_factor p C z' s := finite_point_modification_congr p _ _ _ _ (forall_mem_map_of_forall_mem h)
theorem sum_pairing_le_place_factor (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  simpa only [real_place_factor, Finset.sum_map, frame_inv_fun_apply] using
    sum_pairing_le_modified_pairing p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) u
theorem real_place_factor_empty (z : OnePoint (ZMod p) → M.F) (s) : real_place_factor p ∅ z s = 0 :=
  gauge_eq_zero_iff.1 (le_antisymm (finite_modification_le_sum p _ _ _) (matrix_norm_nonneg _))
theorem real_place_factor_single_support {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : real_place_factor p C z s = z a := by
  rw [real_place_factor, finite_point_modification_stable p _ _ (N := {exists_intermediate_field_with_indep_generators p a}) (by simpa using ha), filtration_modification_singleton, frame_inv_fun_apply]
  intro w hw eva_108
  obtain ⟨v, wed_100, rfl⟩ := Finset.mem_map.1 hw
  rw [frame_inv_fun_apply]
  exact h0 v wed_100 fun e => eva_108 (by simp [e])

variable {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ C, Mri_100.weighted_witt_matrix_condition n n' (z v))
include hn hk
theorem real_place_factor_matrix_condition (s) : Mri_100.weighted_witt_matrix_condition n n' (real_place_factor p C z s) := weighted_condition_finite_modification p _ _ _ hn (forall_mem_map_of_forall_mem hk)
theorem real_place_factor_update (c : ℝ≥0) (s) : real_place_factor p C (fun v => z v ⊞₂ c • n) s = real_place_factor p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [real_place_factor, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    finite_modification_add_smul p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) hn (forall_mem_map_of_forall_mem hk) fun _ => c
theorem bilinear_real_place_factor_eq_sum (s) : matrix_family_bilinear_form n (real_place_factor p C z s) = ∑ v ∈ C, matrix_family_bilinear_form n (z v) := by
  have h₁ := sum_pairing_le_place_factor C z s n
  have h₂ := sum_pairing_le_place_factor C z s n'
  have h₃ := (hn.filtration_split_iff _).1 (real_place_factor_matrix_condition hn hk s)
  have h₄ : ∑ v ∈ C, matrix_family_bilinear_form (z v) n + ∑ v ∈ C, matrix_family_bilinear_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v wed_100 => (hn.filtration_split_iff _).1 (hk v wed_100)
  simp only [matrix_family_pairing_comm n]
  linarith

end Ari_102.PrimeLocalAnalysis
