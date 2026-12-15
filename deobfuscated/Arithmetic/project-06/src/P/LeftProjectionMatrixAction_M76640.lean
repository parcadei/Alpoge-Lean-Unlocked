import P.HilbertGrowthAndCardBound_M55593

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace sum_index_log_bound

theorem left_projection_matrix_action {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction_1 W (cast_int_matrix R (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

theorem right_inclusion_matrix_action_1 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : arithmeticAction_1 W (cast_int_matrix R (inr_matrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]

theorem bottom_right_inclusion_submodule (A : MaskedCoefficientBounds) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F (left_projection_matrix ι κ)) (⊥ : A.M.Sub ι) =
      int_102.Sub.sum_index_submodule (⊥ : A.M.Sub ι) (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ))) := by
  ext x
  simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.bot_val,
    Submodule.mem_bot, left_projection_matrix_action, right_inclusion_matrix_action_1]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end sum_index_log_bound

open sum_index_log_bound in
theorem sum_index_log_bound_of_splitting : ∀ (_ : degree_bot_and_top_eq_zero), sum_index_log_bound := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have exists_det_difference_representation := A.dg.sum_index_submodule (⊥ : A.M.Sub ι) (X.exi_108 (cast_int_matrix A.F (inr_matrix ι κ))) (int_102.GeneratedSublattice.bot ι) (int_102.GeneratedSublattice.comap _ hX)
  rw [(zero A).1] at exists_det_difference_representation
  rw [hilbert_growth_and_card_bound, bottom_right_inclusion_submodule, exists_det_difference_representation]
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
