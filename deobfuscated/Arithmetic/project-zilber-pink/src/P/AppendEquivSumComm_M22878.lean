import P.ExistsBoundedIntegerKernelGenerators_M18095
import P.ExistsUniformValuationBoundOfIsAlgebra_M38006
import P.BlockDiagonalAdjoint_M76958

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U
open finite_scale_index finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison finite_scale_index.SeparatingPolynomialData Matrix

theorem append_equiv_sum_comm {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    bound_succ_of_transfer ((Equiv.sumComm _ _).trans e) y x = bound_succ_of_transfer e x y :=
  ext_sum_coordinates e (fun a => (transfer_eval_product_index y x (.inr a)).trans (transfer_eval_product_index x y (.inl a)).symm) fun a => (transfer_eval_product_index y x (.inl a)).trans (transfer_eval_product_index x y (.inr a)).symm
theorem analytic_sum_comm {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : analytic_polynomial_principle e) : analytic_polynomial_principle ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := exists_split_fin_vector ((Equiv.sumComm _ _).trans e) z
    rw [field_realization_eq_coordinates, block_diagonal_adjoint_eq_pair, block_mul_vec_pair, append_equiv_sum_comm, append_equiv_sum_comm, append_equiv_sum_comm, ad_pair_apply h], fun y x => by rw [field_realization_eq_coordinates, append_equiv_sum_comm, mem_product_domain_iff h, and_comm],
    (product_chart_basepoint h).trans (append_equiv_sum_comm e _ _).symm⟩
theorem low (v : RationalMatrixAlgebraConditions) : polynomial_identity_condition_5 := fun D E j e C h V p k w m l => by
  have a' := arithmetic_family_of_base v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := ProjectivePolynomial.exists_uniform_valuation_bound_of_is_algebraic D j
    have s := analytic_sum_comm (h₀.prod_map_permuted_ratio.2 h)
    have b := field_tower_polynomial_criterion v (exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → complex_coordinate_condition D.n ℝ, block_diagonal_adjoint e q = bound_succ_of_transfer ((Equiv.sumComm _ _).trans ((ProjectivePolynomial.exists_uniform_bound_of_small_sq_integral e₀).trans e)) (block_diagonal_adjoint e₀ (Fin.tail q)) (q 0) :=
      fun q => (ProjectivePolynomial.block_diagonal_eq_head_tail e₀ e q).trans (append_equiv_sum_comm _ _ _).symm
    have z := (h.2.1 p).2 fun i => differential_continuity_condition.ControlledDifferentialFactorization.closed_subset_cone w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.small_range_sequence_of_det z
    obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := addition_formula_derivatives s v (level_three_submodule_compatibility s v) a' b (valuative_field_condition_of_matrix_bounds f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have shifted_commutator_sandwich_eq_zero : E.sd _ = _ := (b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range f)).2.symm.trans ((congrArg _ g2).trans ((b.affine_lie_morphism_of_torsion_fixed _ _ (L.lie_compatible_of_small_range g1)).2.trans (paired_quadratic_form_add s g1)))
    have mul_106 : E₀.sd _ ≤ _ := sandwiched_adjoint_mem (transform_subobject_le_lie (small_range_sequence_restrict s g1))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := l _ _ (auxiliary_kernel_bound s g1).1 lift_compatibility_of_intertwining
    obtain ⟨x1, deformed_anticommutator⟩ := (mem_product_domain_iff s _ _).1 z
    have scaled_product_le_scaled_sq := transform_subobject_le_lie (U := ((E₀.subobject_of_weighted_submodule (block_diagonal_adjoint e₀ (Fin.tail p))).prod ⊤).map (append_linear_map ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.small_range_sequence_of_det x1).2.1 _ u.1 _ u'.1, trivial⟩, (ad_pair_apply s _ _ _ _).symm⟩,
      L.mem_real_span_of_rational_duals.2 fun φ => ⟨(_, _), ⟨L.mem_real_span_of_rational_duals.1 (L.small_range_sequence_of_det x1).2.2 φ, trivial⟩, (linear_map_transfer φ).symm⟩⟩
    have connected_invariant_open_comparison := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (level_three_submodule_compatibility s v γ).1 i
      obtain ⟨y, y', rfl⟩ := exists_split_fin_vector ((Equiv.sumComm _ _).trans ((ProjectivePolynomial.exists_uniform_bound_of_small_sq_integral e₀).trans e)) y
      rw [arithmetic_action_block_sum] at r
      exact ⟨α, i', y, ⟨((mem_product_domain_iff s _ _).1 o.1).1, L.derivation_residue_set_le_iff.2 (fun a u => (mem_place_image_iff.1 u).elim fun _ u => (scaled_product_le_scaled_sq u).elim fun _ u =>
        ((pair_eq_pair_iff_1 _ _ _ _).1 u.2).1 ▸ u.1.1) (mem_residue_iff_exists_lift.2 ⟨_, (congrArg (· ∈ derivation_residue_set _) (transfer_sub _ _ _ _)).mp o.2⟩)⟩, ((pair_eq_pair_iff_1 _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (connected_invariant_open_comparison.trans mul_106) ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans shifted_commutator_sandwich_eq_zero.ge)

end PolynomialMethods.U
