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

private theorem inv_fun_apply_projective_lift (v : OnePoint (ZMod p)) : Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v) = v :=
  Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v

private theorem forall_mem_map_of_forall_mem_1 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), P (Function.invFun (exists_intermediate_field_with_indep_generators p) v) := fun v wed_100 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 wed_100
  rw [inv_fun_apply_projective_lift]
  exact h w hw

theorem real_place_factor_congr_1 (h : ∀ v ∈ C, z v = z' v) : real_place_factor p C z s = real_place_factor p C z' s :=
  finite_point_modification_congr p _ _ _ _ (forall_mem_map_of_forall_mem_1 h)

theorem sum_pairing_le_place_factor (u : M.F) : ∑ v ∈ C, matrix_family_bilinear_form u (z v) ≤ matrix_family_bilinear_form u (real_place_factor p C z s) := by
  have := sum_pairing_le_modified_pairing p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) u
  simp only [Finset.sum_map, inv_fun_apply_projective_lift, matrix_family_pairing_comm _ u] at this
  exact this

open Classical in
theorem real_place_factor_update {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.HomogeneousEliminationData n n' (z v)) :
    MetricCone.HomogeneousEliminationData n n' (real_place_factor p C z s) ∧
      ∀ a ∈ C, real_place_factor p C (fun v => if v = a then z v ⊞₂ n else z v) s = real_place_factor p C z s ⊞₂ n := by
  have the_104 := forall_mem_map_of_forall_mem_1 fun v wed_100 => (Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).2 (hk v wed_100)
  refine ⟨(Mri_100.compatible_ring_filtrations.filtration_split_iff hn _).1 (weighted_condition_finite_modification p _ _ _ hn the_104), fun a ha => ?_⟩
  have := finite_modification_add_smul p _ _ (exists_intermediate_field_with_indep_generators p s) hn the_104 fun v => if Function.invFun (exists_intermediate_field_with_indep_generators p) v = a then 1 else 0
  simp only [Finset.sum_map, inv_fun_apply_projective_lift, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (finite_point_modification_congr p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem real_place_factor_sum {P : Set M.F} (hP : BoxCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, PrimePowerFiberScaling P (x v) (φ v)) {y : M.F}
    (hy : PrimePowerFiberScaling P y fun u => ∑ v ∈ C, φ v u) : real_place_factor p C (fun v => z v ⊞₂ x v) s = real_place_factor p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, PrimePowerFiberScaling P y (fun u => ∑ v ∈ D, φ v u) ∧
      real_place_factor p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = real_place_factor p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, PrimePowerFiberScaling.exists_bounded_local_ideal_expansion hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', adj_100, par⟩ := (hx a).exists_complement_of_equivariant
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v wed_100 => by
        split_ifs
        exacts [hP.box _ (hz v wed_100) _ (hx v).mem, hz v wed_100]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← MetricCone.HomogeneousEliminationData.indep_pair_reassoc adj_100 (real_place_factor_update adj_100 fun v wed_100 => par _ (hz v wed_100)).1 (par y hy.mem), ← e,
        ← (real_place_factor_update adj_100 fun v wed_100 => par _ (mem v wed_100)).2 a (hD (Finset.mem_insert_self a D))]
      refine real_place_factor_congr_1 fun v _ => ?_
      by_cases wed_100 : v = a
      · simp [wed_100, ha]
      · simp [wed_100]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.plane_interpolation_bound hy' fun _ _ => rfl, ← e]
  exact real_place_factor_congr_1 fun v wed_100 => (ite_eq_left wed_100).symm

end Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra
