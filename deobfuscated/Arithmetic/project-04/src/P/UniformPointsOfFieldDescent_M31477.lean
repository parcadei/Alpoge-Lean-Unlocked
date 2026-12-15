import P.RankedValueSpace_M16746
import P.LocalBoundMatrixImage_M87110
set_option autoImplicit false
namespace UniformPoints_1.ValuedFieldPolynomials.Y
open MvPolynomial Set IntermediateField GT UniformBounds_1
theorem uniform_points_of_field_descent (exists_monic_division_degree_bound : UniformBounds_1.tripotent_valuation_extension_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (sub : UniformBounds_1.parabolic_automorphism_condition) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (affine_lie_morphism_of_torsion_fixed : UniformBounds_1.general_type_transfer_of_specialization) : UniformPoints_1.Y.field_point_uniform_lang_count_implication := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' h_arg_11266 h_arg_9583 le h_arg_3448 h_arg_13989 definable_formula_forall_of_reindex h_loc_19234 sum_mul_vec_smul h_arg_10756 weighted_product_pos_and_bound hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := PrimeToLevelCover.is_transcendence_basis_sum_elim p h_arg_9583
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact descent_of_adjoin_eq_top sub exi_145 h_arg_9583 h0 h_arg_3448 h_arg_13989 definable_formula_forall_of_reindex h_loc_19234 sum_mul_vec_smul h_arg_10756 weighted_product_pos_and_bound hd gt hY e
  · push_neg at e
    exact field_map_of_relation_inclusion exists_monic_division_degree_bound dvd_of_frequently_pow_dvd sub exi_145 affine_lie_morphism_of_torsion_fixed h_arg_11266 h_arg_9583 h0 h_arg_3448 h_arg_13989 definable_formula_forall_of_reindex h_loc_19234 sum_mul_vec_smul h_arg_10756 weighted_product_pos_and_bound hd gt hY e
end UniformPoints_1.ValuedFieldPolynomials.Y
