module
public import P.AdjointRelationOfTraceSqEq_M13756
public import P.NormKroneckerEqMul_M72247

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) : real_place_factor p C z s = real_place_factor p C z' s :=
  finite_point_modification_congr p _ _ _ _ (Finset.forall_mem_map.2 fun v wed_100 => by simp only [inv_fun_apply_projective_lift, h v wed_100])
theorem sum_pairing_le_place_factor (u : M.F) : ∑ v ∈ C, matrix_family_bilinear_form u (z v) ≤ matrix_family_bilinear_form u (real_place_factor p C z s) := by
  simpa [matrix_family_pairing_comm u, inv_fun_apply_projective_lift, real_place_factor] using
    sum_pairing_le_modified_pairing p (C.map (exists_intermediate_field_with_indep_generators p)) (fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators p) w)) (exists_intermediate_field_with_indep_generators p s) u
private theorem real_place_factor_translate_3 {n n' : M.F} (hn : Mri_100.compatible_ring_filtrations n n') (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : MetricCone.HomogeneousEliminationData n n' (real_place_factor p C z s) ∧
      real_place_factor p C (fun v => z v ⊞₂ b v • n) s = real_place_factor p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (exists_intermediate_field_with_indep_generators p), Mri_100.weighted_witt_matrix_condition n n' (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)) :=
    Finset.forall_mem_map.2 fun v wed_100 => by rw [inv_fun_apply_projective_lift]; exact hn.weighted_condition_iff_elimination.2 (hk v wed_100)
  have e := finite_modification_add_smul p _ _ (exists_intermediate_field_with_indep_generators p s) hn hk' fun w => b (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)
  simp only [Finset.sum_map, inv_fun_apply_projective_lift] at e
  exact ⟨hn.weighted_condition_iff_elimination.1 (weighted_condition_finite_modification p _ _ _ hn hk'), e⟩
open Classical in
theorem real_place_factor_update {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    MetricCone.HomogeneousEliminationData n n' (real_place_factor p C z s) ∧
      ∀ a ∈ C, real_place_factor p C (fun v => if v = a then z v ⊞₂ n else z v) s = real_place_factor p C z s ⊞₂ n := by
  refine ⟨(real_place_factor_translate_3 hn hk 0).1, fun a ha => ?_⟩
  have e := (real_place_factor_translate_3 (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact real_place_factor_congr_1 fun v _ => by split_ifs <;> simp [box_zero_eq_top]
theorem real_place_factor_sum {P : Set M.F} (hP : BoxCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, PrimePowerFiberScaling P (x v) (φ v))
    {y : M.F} (hy : PrimePowerFiberScaling P y fun u => ∑ v ∈ C, φ v u) :
    real_place_factor p C (fun v => z v ⊞₂ x v) s = real_place_factor p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, PrimePowerFiberScaling P w (fun u => ∑ v ∈ T, φ v u) ∧
      real_place_factor p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = real_place_factor p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (PrimePowerFiberScaling.exists_bounded_local_ideal_expansion hP).congr fun u _ => by simp, by simp [box_zero_eq_top]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨h_arg_6334, o, k⟩ := (hx a).exists_complement_of_equivariant
      have st := (real_place_factor_update (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v wed_100 => k _ (by split_ifs; exacts [hP.box _ (hz v wed_100) _ (hx v).mem, hz v wed_100])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, HomogeneousEliminationData.indep_pair_reassoc o (real_place_factor_update o fun v wed_100 => k _ (hz v wed_100)).1 (k _ hw.mem), ← real_place_factor_congr_1] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← PrimePowerFiberScaling.plane_interpolation_bound hw hy fun _ _ => rfl, ← e]; exact real_place_factor_congr_1 fun v wed_100 => by rw [ite_eq_left wed_100]
end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
