import P.RationalBoxApproximation_M48317
import P.ExistsExponentialCountingParameters_M99568
import P.TraceConjugationInvariant_M25815
import P.SiegelLatticeIntegrality_M54537
import P.SkewPairingOfTendsto_M58074
set_option autoImplicit false

open TorsionPoints_1 in
theorem CanonicalHeights_1.P.TorsionFreeQuotients.torsion_points_over_number_field_bound (absolute_value_extension_of_valuation_reduction : absolute_value_extension_condition_4) (associated_subspace_eq_span_orbit : finite_index_condition) (proj_comp_smul_add : modular_matrix_condition_3) (num : TorsionPoints_1.finite_fiber_closure) {h R : ℕ} {k : SiegelGeometry.finite_place_chordal_distance_properties.Equ_100} {W : SiegelGeometry.WittCoordinateLift h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (exists_invariant_of_bounded_degree : TorsionPoints_1.Over k W) : ∃ N ≤ TorsionPoints_1.exists_uniform_valuation_bound_of_is_algebraic 99 R (Module.finrank ℚ k),
      TorsionPoints_1.Proj (TorsionPoints_1.Hom (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system W)) (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system W)) ⊥) N := by
  obtain ⟨γ, 𝔥, red, adm, cont_diff_at_smul_fderiv_apply⟩ := absolute_value_extension_of_valuation_reduction h R k W sc fd exists_invariant_of_bounded_degree
  obtain ⟨exi_138, sc⟩ := sc
  obtain ⟨-, -, hR⟩ := sc h le_rfl
  have o : local_parameter ℝ (1 : SiegelGeometry.upper_half_plane_relation h ℤ) * -SiegelGeometry.complex_of_rooted_direction_system W = -SiegelGeometry.complex_of_rooted_direction_system W * local_parameter ℝ (1 : SiegelGeometry.upper_half_plane_relation h ℤ) := by
    rw [TorsionPoints_1.P.witt_matrix_condition.local_parameter_one_1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (proj_comp_smul_add (SiegelGeometry.power_series_order_ideal h) h R _ _ (-SiegelGeometry.complex_of_rooted_direction_system W) exi_138 hR
    ((proj_comp_smul_add (SiegelGeometry.power_series_order_ideal h) h R 0 W _ exi_138 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ exists_invariant_of_bounded_degree.1).1 γ) red.1).2 ⟨red, associated_subspace_eq_span_orbit h R _ _ 𝔥 exi_138 hR adm cont_diff_at_smul_fderiv_apply⟩
  exact ⟨N, hN.trans (num.1 4 17 99 R _ _ exi_138 (by omega) (by omega) (num.1 9 16 17 R _ _ exi_138 (by omega) (by omega) le_rfl)), pr⟩

open CanonicalHeights_1.P.TorsionMatrices CanonicalHeights_1.P.TorsionFreeQuotients Matrix Module in
theorem CanonicalHeights_1.P.tendsto_of_completion_fixed (canonical_height_condition_of_polynomial : CanonicalHeights_1.automorphism_lift_equivariance) (absolute_value_extension_of_valuation_reduction : TorsionPoints_1.absolute_value_extension_condition_4) (associated_subspace_eq_span_orbit : TorsionPoints_1.finite_index_condition) (proj_comp_smul_add : TorsionPoints_1.modular_matrix_condition_3) (adj : TorsionPoints_1.residue_ring_matrix_condition) (nm : TorsionPoints_1.finite_fiber_closure) : CanonicalHeights_1.modular_matrix_condition_9 := by
  intro h e W c ε θ dyadic_quadratic_valuation_bound k fd lv U hU
  have s : W ∈ SiegelGeometry.exi_130 h := dyadic_quadratic_valuation_bound.sg
  have d0 : 0 < finrank ℚ k := finrank_pos
  obtain ⟨N, hN, pr⟩ : ∃ N ≤ (2 * finrank ℚ k) ^ ack 7 h, TorsionPoints_1.Proj (TorsionPoints_1.Hom (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system W)) (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system W)) ⊥) N := by
    rcases h with _ | n
    · exact ⟨1, Nat.one_le_pow _ _ (by omega), one_pos, fun x => ⟨0, zero_mem _, fun w _ => Fintype.sum_empty _⟩⟩
    obtain ⟨R, sc, hb⟩ := nm.2.2 n
    have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
    have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
    obtain ⟨N, hN, pr⟩ := torsion_points_over_number_field_bound absolute_value_extension_of_valuation_reduction associated_subspace_eq_span_orbit proj_comp_smul_add nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
      (exists_level_compatible_map dyadic_quadratic_valuation_bound k fun s N n0 => (lv s N n0).imp fun U u =>
        ⟨u.1, fun a ha => (canonical_height_condition_of_polynomial _ e W c ε θ dyadic_quadratic_valuation_bound k lv).2 s N U a n0 u.1 u.2.1 ha⟩)
    rw [← q.finrank_eq] at hN
    exact ⟨N, hN.trans ((hb _ d0).trans (exists_exponential_counting_parameters 5 n _ (Nat.le_add_right 3 2) d0)), pr⟩
  generalize (2 * finrank ℚ k) ^ ack 7 h = X at hN ⊢
  obtain ⟨om, ho⟩ : ∃ om : (SiegelGeometry.power_series_order_ideal h → ℝ) →ₗ[ℝ] (Fin h → ℂ), ∀ v, om v = SiegelGeometry.derivation_to_triples W *ᵥ fun i => (v i : ℂ) :=
    ⟨(SiegelGeometry.derivation_to_triples W).mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _, fun _ => rfl⟩
  have inj : Function.Injective om := fun a b q => injective_period_matrix_mul_vec s ((ho a).symm.trans (q.trans (ho b)))
  have exists_uniform_adjoint_residual_bound := TorsionPoints_1.P.ExtendedDifferentialHypotheses.exists_bounded_integral_denominator s
  obtain ⟨y, self_adjoint_lie_projection_option, H⟩ := trace_pairing_centralizer (TorsionPoints_1.P.witt_matrix_condition.stabilizer_trivial_iff_commute (.theta_relations_of_matrix (-SiegelGeometry.complex_of_rooted_direction_system W))) exists_uniform_adjoint_residual_bound.2.1.1 exists_uniform_adjoint_residual_bound.2.1.2 pr.2 (adj Unit _ _ 1 _ ⊥ exists_uniform_adjoint_residual_bound).2 om
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_pi_fintype, mul_two])).1 inj⟩
    (fun v => by
      rw [ho, ho, CanonicalHeights_1.P.TorsionMatrices.derivation_valuation_bound_mono, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ _) (TorsionPoints_1.P.FiniteMatrixFamily_1.complexify_eq_imaginary_smul s)) U (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem.1 ha
      refine ⟨Sum.elim l.2 (-l.1), ((ho _).trans (lattice_map_eq_mul_vec W _).symm).trans (congrArg _ ?_)⟩
      ext <;> simp [siegel_lattice_integrality, ComplexArithmetic.K.exists_kernel_vector_or_bounded_multiplier]) hU
  have hb := (TorsionPoints_1.P.witt_matrix_condition.stabilizer_trivial_iff_commute _ _).1 self_adjoint_lie_projection_option
  obtain ⟨M, hM⟩ := differentiable_at_of_commutes_with_i (TorsionPoints_1.P.FiniteMatrixFamily_1.complexify_eq_imaginary_smul s) (injective_period_matrix_mul_vec s) period_matrix_mul_inclusion hb
  have pd := ((SiegelGeometry.coefficient_norm_estimate _).1 W s).2.2.1
  have cont_diff_at_smul_fderiv_apply := analytic_bound_of_arithmetic_data s hb hM fun x => (exists_hermitian_quadratic_potential pd (symplectic_inverse_parameter_identity s hb) x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
    (by simpa using pd.posSemidef.dotProduct_mulVec_nonneg x))
  exact ⟨N, _, period_embedding_of_projective_criterion y, M, pr.1, hN, ⟨M, cont_diff_at_smul_fderiv_apply⟩, projective_embedding_mem y, cont_diff_at_smul_fderiv_apply.1, H (M *ᵥ ·) fun v => by rw [ho, ho]; exact hM v⟩
