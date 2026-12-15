import P.ExistsFractionOfAdjoinEq_M55812
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
import P.BoundedAnalyticChartCondition_M95365
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries IsLocalRing
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map exists_leibniz_correction exists_nonzero_product_inv_mem map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds hiding adjoin_eq_top_of_cover
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
abbrev rational_matrix_family_condition {h_arg_2719 Sₜ} {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (_ : uniform_prime_matrix_condition_1 h_arg_2719 Sₜ Q) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ}
  [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) : Prop := Q e 0
abbrev local_prime_condition {h_arg_2719 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (_ : weighted_basis_bound_spec h_arg_2719 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p N N' m : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {P Q : WittCoordinateLift e} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {h h' h₃ b : transform_compatible e.s.N e.K}
  {r : BoundedProductRing e.toLoc} {G G' Γ k k' : transform_compatible e.s.N (BasePointFreeForms m e.W)} {G₀ γ : transform_compatible e.s.N e.W} {ε : BasePointFreeForms m e.W →+* e.w.V} {φ : BasePointFreeForms m e.W →+* BasePointFreeForms m e.W}
variable (E : AdicFiberLiftingHypotheses e) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5)
include E
theorem local_transition_identity {derivation_triple : matrix_ideal_condition_3} (nb : local_prime_condition derivation_triple e.toLoc) (Δ : PowerSeriesFrobeniusLift Λ P) (φ i) : differential_transform_compatible e.H Δ.a (e.exi_103 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.valuation_ring_endomorphism Δ.a.φ (.id _) Δ.F Δ.a.G G _ (affine_relations_of_lift e u.1 f) (valuation_endomorphism_is_frobenius_lift E Δ)
    ⟨1, (E.K Λ).tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds o.pad.1) Δ.a.φ, (one_mul _).symm⟩ map_ring_bifiltration_exp_mul_exp (relation_inv lie_bracket_matrix_intertwine ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (exists_binomial_sum_coefficients (has_lift E) (E.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include zero_free_polydisc_iff_ring_bifiltration
theorem differential_family_estimate_1 {ideal_bound_of_congruent_lifts : ideal_matrix_condition_2} (abs_sum_le_of_forall_le : local_prime_condition ideal_bound_of_congruent_lifts e.toLoc) (Δ : PowerSeriesFrobeniusLift Λ P) (tez_100 : e.CompatibleLieCongruences Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.transform_relation h₃ Δ.h)
    {G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} (wn : differential_family_bound p e.H e.μ Λ G) (w : e.CompatibleLieCongruences Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, Inv_100 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ SelfAdjointLieProjection e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ CoordinateComplexityBounds 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * bounded_weighted_family_estimate e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := sl
  obtain ⟨j, derivation_coordinate_eq_sum, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 s2
  have o := Δ.ok.1
  have deriv_eq_sub_base_value : bounded_weighted_family_estimate e j ∈ growth_subalgebra.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (bounded_weighted_family_estimate e j) (is_unit_det_of_mem_group w.1), ← mul_vec_eq_zero_of_det_ne_zero]; exact mul_mem (inv_mem_and_lie_automorphism e.hH.1 w.1).1 tez_100.1
  have cm : com_120 e.valuation_ring_endomorphism (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := eq_of_weighted_matrix_eq ((E.analytic_growth_of_local_bounds (adjoin_range_comp_eq_top w.1) w.2.2).1.mul_left_cancel (by
    have := tez_100.2.2
    rw [mul_vec_eq_zero_of_det_ne_zero, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : ControlledFiberMap p e.H Δ.a e.valuation_ring_endomorphism constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous (valuation_endomorphism_is_frobenius_lift E Δ)]; exact (E.K Λ).tendsto_of_flat_valuation_transfer o E.deriv_eval_eq_sum_linear_coeff_mul_deriv _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := abs_sum_le_of_forall_le Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.exists_uniform_valuation_bound_of_is_algebraic.1 (witt_constant_coeff_1 E zero_free_polydisc_iff_ring_bifiltration) fb wn
    ⟨(E.algebraic_adjoin_of_dimension_gap (.id _) derivation_coordinate_eq_sum).1.1, fun a b c => germ_bound_of_growth_group deriv_eq_sub_base_value a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_le_4472, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1).2 Y y
  obtain ⟨_, bounded_analytic_chart_condition, valuation_ideal_data_of_condition⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, theta_auxiliary_polynomial_bound E zero_free_polydisc_iff_ring_bifiltration a1 ?_, derivation_coordinate_eq_sum, mul_vec_eq_zero_of_det_ne_zero⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analytic_at_det_of_entries y2), map_mul]
  exact mul_mem deriv_eq_sub_base_value ((E.algebraic_adjoin_of_dimension_gap (.id _) (bounded_analytic_chart_condition.aut valuation_ideal_data_of_condition (bounded_analytic_chart_condition.mab_100 valuation_ideal_data_of_condition y2 (E.homogeneous_relation_matrix ▸ h_le_4472))).2).2.2 _)
theorem frobenius_lift_level_compatibility {derivation_triple : matrix_ideal_condition_3} (nb : local_prime_condition derivation_triple e.toLoc) {ideal_bound_of_congruent_lifts : ideal_matrix_condition_2} (abs_sum_le_of_forall_le : local_prime_condition ideal_bound_of_congruent_lifts e.toLoc) (auxiliary_polynomial_substitution_1 : ∀ P Q : WittCoordinateLift e, rational_matrix_point_condition P Q → rational_matrix_point_condition Q P) (Δ : PowerSeriesFrobeniusLift Λ P)
    (m : CompatibleLevelCorrespondences P h b) (sl : e.transform_relation h h₃) {G : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} (wn : differential_family_bound p e.H e.μ Λ G) (w : e.CompatibleLieCongruences Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : BasePointFreeForms Δ.m e.W →+* BasePointFreeForms 1 e.W) (κ : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) (P' : WittCoordinateLift e), valuation_transform_condition e.H Λ κ ∧ RingBifiltration e.H e.μ κ ∧ CoordinateComplexityBounds 0 Λ κ ∧
      dist_le_of_observable_family_close (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ rational_matrix_point_condition P P' ∧ P'.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ DifferentialGeneratingSystem P' h₃ b ∧
      witt_matrix_compatibility Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, s1, tez_100⟩ := frobenius_constant_coeff_compatibility E zero_free_polydisc_iff_ring_bifiltration auxiliary_polynomial_substitution_1 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_arg_7976, derivation_coordinate_eq_sum, mul_vec_eq_zero_of_det_ne_zero⟩ := differential_family_estimate_1 (r := r) E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le Δ tez_100 (transform_relation_trans (transform_relation_symm sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.frobenius_constant_coeff_compatibility
  have o := Δ.ok.1
  have K := E.K Λ
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ prod_vars_is_homogeneous E.coordinate_weight (has_lift E)
  have q := block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  have pro_100 := invariant_siegel_family_comp K o (E.K ⊤) (affine_relations_of_lift e u.1 f) ack_lower_bounds (local_transition_identity E nb Δ φ) f2 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine le_top z.2.2.1 (z.2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ SelfAdjointLieProjection e.H (exi_103 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, self_adjoint_projection_replace (pull K o (E.K ⊤) (affine_relations_of_lift e u.1 f) ack_lower_bounds (local_transition_identity E nb Δ φ) E.deriv_eval_eq_sum_linear_coeff_mul_deriv y.1 y) (exi_103 Δ.c).φ (exi_103 Δ.c).G⟩
  have mixed_anticommutator_eq_scaled_delta := E.mab_100 u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds _)))
  obtain ⟨P', r', v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e (h₃ * bounded_weighted_family_estimate e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : rational_matrix_point_condition P P' := E.trans n (rational_matrix_condition_of_etale_solutions r' (by
    rw [show commuting_span_involution_bound e (Y'.map e.ι) = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e Y') from rfl, ← map_mul (arithmetic_analytic_parametrization_base_change e), Matrix.mul_assoc, ← map_mul (bounded_weighted_family_estimate e), e1, map_mul (bounded_weighted_family_estimate e) (_ * _),
      ← Matrix.mul_assoc, ← mul_vec_eq_zero_of_det_ne_zero, map_mul (arithmetic_analytic_parametrization_base_change e)]
    exact u) v t)
  obtain ⟨y', a', E', s, mem_level_three_of_related, on⟩ := exists_data_of_etale_solution v
  have mul_106 : (κ * Δ.k.map ξ).map constantCoeff ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).1), e1]
    exact mul_mem (mul_mem derivation_coordinate_eq_sum shifted_commutator_sandwich_eq_zero) (E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_arg_7976, y.1, rational_point_congr n' s, mem_level_three_of_related, ?_, ⟨φ, f, pro_100⟩, E', on, rfl⟩
  obtain ⟨-, blm_100, F', def_100, par_102⟩ := pro_100
  exact ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨_, mul_106, rfl⟩, induced_homology_map (induced_homology_map blm_100 _) _, mul_mem (adjoin_range_comp_eq_top w.1) ((E.algebraic_adjoin_of_dimension_gap (.id _) mul_106).2.2 _), Δ.c, _, etale_solution_reindex_iff v s, φ, _, f,
    controlled_fiber_map_base_change def_100 _ q, homogeneous_relations_change_basis w.2.2 (map_of_intertwining par_102 _ q)⟩
end finite_scale_index.RankedValueSpace.Y
