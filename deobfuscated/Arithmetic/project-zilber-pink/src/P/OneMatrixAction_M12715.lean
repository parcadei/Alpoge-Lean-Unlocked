import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module

theorem congruent_mul_left {n M : ℕ} {A B : transform_compatible n ℤ} (C : transform_compatible n ℤ) (h : ConjugatePeriodLattice M A B) : ConjugatePeriodLattice M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem matrix_mul_action_eq_comp_apply {n : ℕ} (γ δ : matrix_transformation_group n) (S : Set (complex_coordinate_condition n ℝ)) : arithmeticAction_1 (γ * δ) '' S = arithmeticAction_1 γ '' (arithmeticAction_1 δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [arithmeticAction_1, arithmeticAction_1, arithmeticAction_1, mulVec_mulVec, ← lift_mul_eq_lift_add]
theorem one_matrix_action {n : ℕ} (S : Set (complex_coordinate_condition n ℝ)) : arithmeticAction_1 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)).trans S.image_id'

theorem canonical_heights : F.CanonicalHeights_1 := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (lift_mul_inv_and_inv_mul γ).1, (lift_mul_inv_and_inv_mul γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, mul_ad_eq_ad_mul h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, one_matrix_action _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨SurjectiveParabolicLieEndomorphism.mul h.1.1 h'.1.1, by rw [matrix_mul_action_eq_comp_apply, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (congruent_mul_left γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨SurjectiveParabolicLieEndomorphism.exi_104 h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action])⟩, fun i j => by
        have := congruent_mul_left γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end finite_scale_index.L
