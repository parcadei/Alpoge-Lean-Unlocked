import P.LinearDifferentialOperatorIdentity_M49077
import P.AffineRowDerivative_M81585

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.J
open Matrix finite_scale_index finite_scale_index.valuation_matrix_subring
open K (product_coordinate_model_of_automorphic_norm)
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)
open M (smul_mixed_monomial_inl GermExpressionBound)
theorem valuation_preserved_by_realization (lv : finite_scale_index.F.CanonicalHeights_1) {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} (is : Is o 1 C 3 m) {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K}
    {ψ : T.F →+* μ.M} (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : local_membership_condition (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.Hom D (inv_height_bound_iff_mul_mem γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (inv_height_bound_iff_mul_mem γ)).2 ⟨1, one_pos, k γ hγ, inv_height_bound_iff_mul_mem γ⁻¹, k _ (inv_mem hγ), (L.lift_mul_inv_and_inv_mul γ).2, (L.lift_mul_inv_and_inv_mul γ).1,
    fun i j => ⟨by simp [inv_height_bound_iff_mul_mem], by simp [inv_height_bound_iff_mul_mem]⟩⟩
  exact P.lift_fixes_value transcendence_basis_specialization_step prime_field_principle_holds_1 ((is.norm_kronecker_eq_mul g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem exists_theta_relation_polynomials {F : ℕ → ℕ} (H : IrreducibleChartCriterion F) (lv : finite_scale_index.F.CanonicalHeights_1) (exists_injective_aeval_in_adjoin : M.subst_hom_valuation_extension F) (en : M.local_field_valuation_condition_2 F) (jacobian_minor_criterion : modular_matrix_property_1 F) (exists_integral_lift_of_integer : witt_weighted_submodule_membership_condition F) (power_series_lift_comparison : intermediate_field_continuity_condition_3) (gb : exists_full_rank_short_word_system)
    (kl : trace_determinant_and_coordinate_identities) : germ_expression_extension_with_witnesses (mem_succ_of_bounded_iteration F) := by
  rintro T D o C m is R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x₁, hx₁⟩ hc weierstrass_invariants_and_torsion_mem v e v' e' l₁ l₂
  obtain ⟨exi_145, ms, x, g, galois_valuation_estimate, xs, integral_and_residue_independent⟩ := id cont_diff_at_smul_fderiv_apply
  obtain ⟨f, hf, exists_invariant_of_bounded_degree⟩ := jacobian_minor_criterion.1 T D o C m is R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x₁, hx₁⟩ hc weierstrass_invariants_and_torsion_mem v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((prime_field_principle_holds_1 T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, h_arg_11626⟩ := transcendence_basis_specialization_step.co _ a₀
  obtain ⟨Q, w, b, ok, is_unit_of_invertible_change, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (orbit_subring T m.Γ x) transcendence_basis_specialization_step hc₀ h_arg_11626 hx (fun _ => mem_orbit_subring_iff) s E₀ finite_closure_of_mul_sub_mul
  obtain ⟨ξ, hξ⟩ := (exists_injective_aeval_in_adjoin T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := exists_bounded_centralizer_of_general_position hξ
  obtain ⟨π, pb, complex_coordinate_components⟩ := exists_valuation_preserving_realization T g
  obtain ⟨π', pl, h_arg_1863⟩ := transcendence_basis_specialization_step.pull g π pb
  have h_loc_21622 : a₀.GeneratedFunctionAlgebra ξ := one_smul T.G ξ ▸ generated_algebra_of_general_position a₀ hξ hx 1
  obtain ⟨κ, h_arg_2152, h_arg_10228, hκ⟩ := exists_integral_lift_of_integer T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' transcendence_basis_specialization_step
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl integral_and_residue_independent h_loc_21622 h_loc_21622
  choose j hj using fun (u : BoundedLatticePairs s.m) k => jacobian_minor_criterion.1 T D o C m is R s E₀ K μ ψ a₀ c₀ cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x, hx⟩ hc₀ h_arg_11626 (det_scaled_evaluations_eq_smul u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, h_loc_17516⟩ := exists_bounded_degree_representation (ms.2 a₀.I)
  have l : R ≤ F R := (AckermannBounds_1.le_expanded_bound_of_level_le 9 R).trans (H.g.le R)
  have height_one_prime_weight : s.N ≤ R := (finite_closure_of_mul_sub_mul.2.1.1.ge.trans (rank_le_width E₀)).trans exi_145
  have exists_uniform_factorial_threshold : a₀.GeneratedFunctionAlgebra (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans galois_valuation_estimate.1).symm
    rw [ConvexCoordinateChart.GeneratedFunctionAlgebra, e, homogeneous_iff_eval_smul.1 (ideal_tuple_mul_coordinate a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.OrderedFamilyIso D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.rank_eq_rows_of_right_inverse e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H transcendence_basis_specialization_step hc₀ pl h_arg_1863 (j := of j) power_series_lift_comparison (integer_exponent_data_mono ms.1 l) (height_one_prime_weight.trans l) gp iso galois_valuation_estimate (h_arg_11626 x hx) hx (valuation_preserved_by_realization lv is transcendence_basis_specialization_step) pb complex_coordinate_components
    (fun j => (hp j).imp fun _ h => ⟨AckermannBounds_1.closed_projective_embedding_mono h.1 l, h.2⟩) h_loc_17516 (fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (xs j) l)
    (arithmetic_projector_data_pi.2 fun i => ((en T m R ms.1 _).2 (coordinate_degree_bound_3 (PolynomialMethods.K.P.exists_rescaled_parameter_bounds ms.1.1) i)).1 ξ)
    (arithmetic_projector_data_pi.2 fun i => (congrArg _ ((eval_action_1 g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (integral_and_residue_independent i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj h_arg_2152 (h_arg_10228 x hx exists_uniform_factorial_threshold) hκ
  have u := (product_coordinate_model_of_automorphic_norm H.g (integer_exponent_data_mono ms.1 l).1).up (Nat.zero_le 28)
  have t := PolynomialAbsoluteValue_3.chart_comparison_of_graded_generators H.g H.r1 en H.pow_100 exists_integral_lift_of_integer kl ⟨integer_exponent_data_mono ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨AckermannBounds_1.closed_projective_embedding_mono h.1 (l.trans u), h.2⟩⟩ transcendence_basis_specialization_step gp hc₀ hc h_loc_21622 (one_smul T.G ξ ▸ generated_algebra_of_general_position a hξ hx₁ 1) ((height_one_prime_weight.trans l).trans u) ok is_unit_of_invertible_change re hw' r l₁ l₂ hf
    (exists_invariant_of_bounded_degree.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((product_coordinate_model_of_automorphic_norm H.g (integer_exponent_data_mono ms.1 l).1).arithmetic_function_family_of_intertwining 28) ≤ mem_succ_of_bounded_iteration F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((product_coordinate_model_of_automorphic_norm H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', AckermannBounds_1.closed_projective_embedding_mono p1 z, p2⟩, q⟩
end PolynomialMethods.C.J
