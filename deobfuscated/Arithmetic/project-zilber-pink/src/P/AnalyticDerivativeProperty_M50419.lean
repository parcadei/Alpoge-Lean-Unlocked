import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y b : complex_coordinate_condition D.n ℝ} {w : complex_coordinate_condition D.n ℂ}

theorem analytic_derivative_property_1 : N.complexity_derivative_condition := fun D ι _ e t y h o' zero_free_polydisc_iff_ring_bifiltration => by
  have p := mem_homogeneous_system_1 h
  have o : CommutingAdjointFamily_1 D.L y e := ⟨o'.adjoint_commutator_estimate, o'.com_108, o'.sl2⟩
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def p) ((finite_place_sum_mem (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.cont_diff_at_complex_linear_apply p _ c Real.exp
  have q := complex_structure_eigenvector (subset_polynomial_exp_ad p (finite_place_sum_mem p _) (finite_place_sum_mem p fun i => -(t i - 1)) (o.transfer_derivation_bounds p (fun i => Real.log (t i)) _))
  have m := exp_ad_mem (finite_place_sum D.L y e fun i => Real.log (t i)) h
  simp only [← (exp_ad_and_neg_eq c).1, Real.exp_neg, Real.exp_log (zero_free_polydisc_iff_ring_bifiltration _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.exists_rational_intertwiner_of_weight_vanishing D y *ᵥ e i) = exp (ad D.L ℝ (finite_place_sum D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, frame_residual, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.exists_rational_intertwiner_of_weight_vanishing D y = affine_map_intertwines D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -finite_place_sum D.L y e fun i => -(t i - 1) := by
    rw [ad_sum_1, sum_mulVec, finite_place_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.com_108 i
    rw [ad_mul_vec_eq_neg_swap, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.adjoint_commutator_estimate i j).1, (o.adjoint_commutator_estimate i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.adjoint_commutator_estimate i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [ad_smul_of_comm_ring, smul_mulVec, this, siegel_lattice_integrality]; module
  have power_growth_estimate_of_le_pow := congrArg (complexify_coordinates _) (show exp (ad D.L ℝ (finite_place_sum D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(finite_place_sum D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (finite_place_sum D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ finite_place_sum D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.weighted_transform_of_iteration, o.weighted_product_bound p, o.lie_residual_commutes p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.exists_rational_intertwiner_of_weight_vanishing D y = affine_map_intertwines D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (zero_free_polydisc_iff_ring_bifiltration i).ne' • affine_map_intertwines D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (projections_of_pos_eigenvector q).2 <;>
  · rw [IsHypersurfacePresentation.e2, ad_smul_of_comm_ring, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← IsHypersurfacePresentation.complex_structure_intertwine, complex_structure_intertwines_adjoint, complex_structure_intertwines_adjoint, n1, I_sq]
    simp only [block_coordinates_eq_real, ← power_growth_estimate_of_le_pow, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end finite_scale_index.L
