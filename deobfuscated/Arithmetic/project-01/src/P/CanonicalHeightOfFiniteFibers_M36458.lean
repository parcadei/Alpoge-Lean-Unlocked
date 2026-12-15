import P.DerivationEmbeddingInvariance_M42459
import P.ExistsExponentialCountingParameters_M99568
import P.TraceConjugationInvariant_M25815
import P.SiegelLatticeIntegrality_M54537
set_option autoImplicit false

open CanonicalHeights_1.P.TorsionMatrices Matrix Module in
theorem CanonicalHeights_1.P.canonical_height_of_finite_fibers (canonical_height_condition_of_polynomial : CanonicalHeights_1.automorphism_lift_equivariance) (absolute_value_extension_of_valuation_reduction : TorsionPoints_1.absolute_value_extension_condition_4) (associated_subspace_eq_span_orbit : TorsionPoints_1.finite_index_condition) (proj_comp_smul_add : TorsionPoints_1.modular_matrix_condition_3) (residue_matrix_condition_holds : TorsionPoints_1.modular_residue_matrix_condition) (adj : TorsionPoints_1.residue_ring_matrix_condition)
    (nm : TorsionPoints_1.finite_fiber_closure) : CanonicalHeights_1.theta_number_field_differential_condition := by
  intro h e W c ε θ dyadic_quadratic_valuation_bound k fd lv y hy hl
  obtain ⟨a, rfl⟩ := exists_period_preimage_1 y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (period_embedding_of_projective_criterion a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ SiegelGeometry.exi_130 (n + 1) := dyadic_quadratic_valuation_bound.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen absolute_value_extension_of_valuation_reduction associated_subspace_eq_span_orbit proj_comp_smul_add residue_matrix_condition_holds adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (exists_level_compatible_map dyadic_quadratic_valuation_bound k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (canonical_height_condition_of_polynomial _ e W c ε θ dyadic_quadratic_valuation_bound k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (commute_local_parameter_pow s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : TorsionPoints_1.exists_uniform_valuation_bound_of_is_algebraic 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (exists_exponential_counting_parameters 5 n _ (Nat.le_add_right 3 2) d0)
  generalize TorsionPoints_1.exists_uniform_valuation_bound_of_is_algebraic 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap period_linear_action (AddSubgroup.closure
    {y' | CanonicalHeights_1.RelativelyClosedPullbackField W W C y' ∧ ∀ l ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _, y' l ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, projective_embedding_mem b⟩)) g
  obtain ⟨N, hN⟩ := differentiable_at_of_commutes_with_i (TorsionPoints_1.P.FiniteMatrixFamily_1.complexify_eq_imaginary_smul s) (injective_period_matrix_mul_vec s) period_matrix_mul_inclusion hb.1
  have pd := ((SiegelGeometry.coefficient_norm_estimate _).1 W s).2.2.1
  refine ⟨N, analytic_bound_of_arithmetic_data s hb.1 hN fun x => (exists_hermitian_quadratic_potential pd (symplectic_inverse_parameter_identity s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (TorsionPoints_1.local_parameter ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
