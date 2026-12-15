import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.SpecializeRenameEqAevalMap_M04426
import P.FieldRangeLeOfRatiosGenerate_M54464

set_option autoImplicit false
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1

theorem finite_condition_of_even_theta (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) : analytic_continuation_property := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := analytic_parametrization_of_coordinates (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := le_one_sub_inv_mul ((LinearApproximation.A.number_field_valuation_condition_holds_10.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi⟩ := exists_quartic_duplication_matrix PolynomialMatrix_4.analytic_function_continuity_condition.modular_matrix_regularity PolynomialMatrix_4.analytic_function_continuity_condition.lie_word_bound_of_extension PolynomialMatrix_4.analytic_function_continuity_condition.mv_polynomial_condition_holds_2 exists_uniform_lattice_bound_1
    (h.up (fun _ => id) (by omega) (PolynomialMatrix_4.AnalyticDegreeBounds.lie_word_list_mono h.exists_injective_aeval_in_adjoin (by omega)))
    (PolynomialMatrix_4.analytic_function_continuity_condition.finite_list_condition_holds _ _ (A 3 R) (by omega) (by rw [length_analytic_index_list, cd]; omega)
      (((LinearApproximation.A.number_field_valuation_condition_holds_10.1 _ _ _ 0).2.2.2.2.2.2.1 (exists_smooth_analytic_chain id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := PolynomialMatrix_4.analytic_function_continuity_condition.polynomial_method _ L 14 _ (by omega) (by norm_num) exists_square_decomposition_of_quartic (lie_word_bound_mono exi_119 (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, eq_zero_of_pairing_vanishes id, by omega, hK, h.ana_103.continuous, injective_coordinate_parametrization, h.weierstrass_invariants_and_torsion_mem,
    fun i => i.rec exists_affine_fourth_power_repr fun p => count_le_succ_height_mul_pi p.1 p.2⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1
