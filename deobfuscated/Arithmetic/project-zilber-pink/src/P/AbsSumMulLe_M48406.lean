import P.GeneralTypeFiniteSupCondition_M36181
import P.LinearMapBracketCondition_M28664

set_option autoImplicit false
namespace ArithmeticAlgebra.MatrixSubspaceNorms
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.Lie finite_scale_index.LT finite_scale_index.LT.A

theorem abs_sum_mul_le : H.exists_full_rank_ad_intertwiner := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, psi_middle_block, psi_right_coordinate, valuation_append_apply, -⟩ := exists_compatible_coordinate_change (E := ⊥) (lie_subspace_of_subspace (derivative_lie_compatible h).2.1)
  have inj : Function.Injective (not_mem_of_residue_relations φ).mulVec := Function.LeftInverse.injective psi_middle_block
  have q : exists_positive_trace_ratio (φ.map (Int.cast : ℤ → ℚ)) = graph_coordinates φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (graph_coordinates φ).mulVec := fun x y e => block_map_injective (inj ((block_coordinates_mul_vec φ x).symm.trans ((congrArg block_mem_lie_algebra_iff e).trans (block_coordinates_mul_vec φ y))))
  have hr : ∀ x, graph_coordinates φ * ad L' ℝ x = ad D.L ℝ (graph_coordinates φ *ᵥ x) * graph_coordinates φ := fun x => ext_iff_mulVec.2 fun y => block_map_injective (by
    simp only [← mulVec_mulVec, coordinates_ad_mul_vec, block_coordinates_mul_vec, hm])
  have exists_uniform_power_eq : ∀ x, x ∈ derivation_residue_set (D.aev_100 U) ↔ ∃ u, graph_coordinates φ *ᵥ u = x := fun x => ⟨fun a => (logarithmic_size_estimate ((valuation_append_apply exists_alg_equiv_of_fixed_values _).trans (congrArg ψ (scalar_action_fixes_real x)))).imp fun y e =>
    block_map_injective (by rw [block_coordinates_mul_vec, e, psi_right_coordinate _ (root_coordinate_mem.2 a)]), fun ⟨y, e⟩ => root_coordinate_mem.1 (by rw [← e, block_coordinates_mul_vec]; exact mU _)⟩
  have l := derivation_residue_set_le_iff.2 (linear_map_bracket_condition h)
  obtain ⟨b, i, j⟩ := exists_residue_representative_mod_inf h h.2.2
  obtain ⟨J', rfl⟩ := (exists_uniform_power_eq b).1 i
  obtain ⟨p, e⟩ := adjoint_intertwining_submodules (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_inf.le j).2 _ (l ((exists_uniform_power_eq _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((central_residue_eq_zero h ((exists_uniform_power_eq _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (exists_uniform_power_eq w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) exists_uniform_power_eq l h.2.2 ad_mem_derived_subspace
  have t : derivation_residue_set (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = derivation_residue_set (D.aev_100 U) := by
    rw [← Submodule.map_top, map_mem_of_generators_mem, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (exists_uniform_power_eq x).2 ⟨u, e⟩, fun a => ((exists_uniform_power_eq x).1 a).imp fun u e => ⟨mem_derivation_residue_set_top, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => rat_matrix_map_injective (inj
    ((matrix_lift_mul_2 φ x).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses e).trans (matrix_lift_mul_2 φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      rat_matrix_map_injective (by simp only [← mulVec_mulVec, bilinear_form_transform, matrix_lift_mul_2 φ, hm]), le_antisymm (derivation_residue_set_le_iff.1 t.le) (derivation_residue_set_le_iff.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end ArithmeticAlgebra.MatrixSubspaceNorms
