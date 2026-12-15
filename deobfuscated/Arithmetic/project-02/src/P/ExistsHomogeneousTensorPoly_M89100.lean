import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace scheme_local_property

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def exists_homogeneous_tensor_poly (Y : ProjectiveImageCriterion L K) (z : K) (hz : z ≠ 0) : ProjectiveImageCriterion L K where
  M := Y.M + 1 + Y.M
  x := Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x fun i => Y.x i * z
  x_zero := by
    have h : (0 : Fin (Y.M + 1 + (Y.M + 1))) = Fin.castAdd (Y.M + 1) (0 : Fin (Y.M + 1)) := rfl
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) 0 = 1
    rw [h, Fin.append_left, Y.x_zero]
  x_ne := by
    intro j
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) j ≠ 0
    refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
      (motive := fun j => Fin.append Y.x (fun i => Y.x i * z) j ≠ 0) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Y.x_ne i
    · rw [Fin.append_right]; exact mul_ne_zero (Y.x_ne i) hz
  integral_comparison_eq := by
    rw [eq_top_iff, ← Y.integral_comparison_eq]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem tensor_point_cast_add (Y : ProjectiveImageCriterion L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (exists_homogeneous_tensor_poly Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem tensor_point_nat_add (Y : ProjectiveImageCriterion L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (exists_homogeneous_tensor_poly Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem projective_image_fiber_chart (Y : ProjectiveImageCriterion L K) (z : K) (hz : z ≠ 0) (j : Fin ((exists_homogeneous_tensor_poly Y z hz).M + 1)) :
    ∃ b, Y.exists_chart_for_parameter_fiber b ≤ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j ∧
      (z ∈ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j ∨ z⁻¹ ∈ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.exists_chart_for_parameter_fiber b ≤ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j ∧
      (z ∈ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j ∨ z⁻¹ ∈ (exists_homogeneous_tensor_poly Y z hz).exists_chart_for_parameter_fiber j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [tensor_point_cast_add]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [tensor_point_cast_add, tensor_point_nat_add]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [tensor_point_nat_add]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [tensor_point_cast_add, tensor_point_nat_add]
      field_simp

end scheme_local_property

theorem scheme_local_property : global_valuation_bound := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', over_object, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', over_object, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨scheme_local_property.exists_homogeneous_tensor_poly Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := scheme_local_property.projective_image_fiber_chart Y' a h0 j
        obtain ⟨b, hb⟩ := over_object b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := scheme_local_property.projective_image_fiber_chart Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end w_arith.ValuedFieldExtensions_1
