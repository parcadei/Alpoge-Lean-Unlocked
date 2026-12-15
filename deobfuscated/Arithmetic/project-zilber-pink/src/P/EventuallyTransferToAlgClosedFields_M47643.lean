import P.IntegralOfDerivationValuationBounds_M33789

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.LocalSubgroupData
open Matrix Complex Filter Topology finite_scale_index.analytic_matrix_data.Ab
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (H : IrreducibleChartCriterion) {k w r : ℕ} {x y : complex_coordinate_condition D.n ℝ} {T : RationalAndLocalMatrixData D} {β : matrix_transformation_group D.n} {e : transform_compatible D.n ℝ}
  {θ η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {h h' : transform_compatible D.n ℂ}

def Q (k : ℕ) (e : transform_compatible D.n ℝ) (η θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (h : transform_compatible D.n ℂ) (x : complex_coordinate_condition D.n ℝ) : Prop :=
  ∃ T : RationalAndLocalMatrixData D, T.σ = .refl ℂ ∧ T.y = x ∧ K.theta_pair_condition T k η θ ∧ T.h * e.map ofReal = h * e.map ofReal

include H K in
theorem exists_local_parameter_transform (cm : graded_fraction_analytic_extension_condition) (contract_wedge : admissible_transform D e) (s : T.σ = .refl ℂ) {Γ : Subgroup (matrix_transformation_group D.n)} (i : Γ.relIndex (D.norm_kronecker_eq_mul 3) ≠ 0)
    (p : ∀ γ ∈ Γ, γ ∈ D.norm_kronecker_eq_mul 3 → ∃ β ∈ D.norm_kronecker_eq_mul 3, T.h * local_parameter D γ * e.map ofReal = local_parameter D β * T.h * e.map ofReal) :
    ∃ a, rational_transform_condition_1 D a ∧ intermediate_field_of_polynomial_hypotheses D a * e.map ofReal = T.h * e.map ofReal ∧ exists_positive_trace_ratio a *ᵥ T.y = T.y' := by
  obtain ⟨c, a1, a2, a3, le_one_sub_inv_mul, -⟩ := (H.jacobian_matrix_identity D K T).2.2.2.2.2.2.1
  rw [s] at a1 le_one_sub_inv_mul
  replace le_one_sub_inv_mul : c.h = T.h⁻¹ := le_one_sub_inv_mul
  have u := T.ok.2.2.1.1
  have z : ∀ γ ∈ D.norm_kronecker_eq_mul 3, local_parameter D γ * e.map ofReal = e.map ofReal * local_parameter D γ := fun γ m => local_parameter_inverse_identity γ ▸ matrix_intertwines_complexification K H T contract_wedge (rational_matrix_of_level_three H m)
  obtain ⟨a, q, p1, p2⟩ := cm D e c Γ contract_wedge a1 (conjugate_commutation_criterion H contract_wedge a1) i fun γ m => (p γ m.1 m.2).imp fun β b => ⟨b.1, calc
    _ = T.h⁻¹ * (T.h * local_parameter D γ * e.map ofReal) * T.h⁻¹ := by rw [le_one_sub_inv_mul, mul_assoc T.h, nonsing_inv_mul_cancel_left _ _ u, z γ m.2]
    _ = _ := by rw [b.2, mul_assoc (local_parameter D β), conjugate_commutation_criterion H contract_wedge s, ← mul_assoc (local_parameter D β), mul_assoc T.h⁻¹,
      mul_nonsing_inv_cancel_right _ _ u, z β b.1, ← mul_assoc, ← le_one_sub_inv_mul, conjugate_commutation_criterion H contract_wedge a1]⟩
  have q' := ((H.el D).2.1 a q).1
  have ist_101 := analytic_matrix_data.K.trace_ratio_mul_inverse q.1
  replace p1 : e.map ofReal * intermediate_field_of_polynomial_hypotheses D a = _ := (Matrix.map_mul (f := ofRealHom)).symm.trans p1
  refine ⟨_, q', ?_, by rw [← a3, ← p2, mulVec_mulVec, mul_eq_one_comm.1 ist_101, one_mulVec, a2]⟩
  have ite_101 : intermediate_field_of_polynomial_hypotheses D a * intermediate_field_of_polynomial_hypotheses D a⁻¹ = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans
    ((congrArg (·.map ofReal) ist_101).trans (Matrix.map_one _ ofReal_zero ofReal_one))
  rw [← mul_one (T.h * _), ← ite_101, ← mul_assoc, mul_assoc T.h, p1, le_one_sub_inv_mul, ← mul_assoc, conjugate_commutation_criterion H contract_wedge s, mul_nonsing_inv_cancel_right _ _ u,
    matrix_intertwines_complexification K H T contract_wedge q']

variable {K} (B : AnalyticParametrization 3 k θ)
include H B
theorem eventually_transfer_to_alg_closed_fields (s : T.σ = .refl ℂ) (j : K.theta_pair_condition T k η θ) : ∀ᶠ x in 𝓝[D.X] T.y, Q K k e η θ T.h x := by
  obtain ⟨t, p⟩ := (H.jacobian_matrix_identity D K T).2.2.2.2.2.2.2.2.1 s
  filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((H.complex_of_rooted_direction_system D K _ T.ok.2.2.1 _ T.ok.1 _ t).2.1 _
    self_mem_nhdsWithin), eventually_all.2 fun i => eventually_eventually_nhdsWithin.2 ((p _ _ _).1 (j i)).2,
    self_mem_nhdsWithin] with x a b hx
  obtain ⟨d, d1, d2, -, analytic_complexity_bound, -, derivation_six_eq_zero⟩ := mk K H T T.ok.2.2.1 hx (a T.ok.2.2.1).1 (H.jacobian_matrix_identity D K T).1
  exact ⟨d, d1, d2, fun i => derivation_six_eq_zero _ _ _ (integral_of_derivation_valuation_bounds H (B.2.2.1 i).1 (a T.ok.2.2.1).2) (b i), by rw [analytic_complexity_bound]⟩
theorem shift (contract_wedge : admissible_transform D e) (a : Q K k e η θ h x) (b : Q K k e η θ h' x) (p : Q K k e η θ h y) : Q K k e η θ h' y := by
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := a
  obtain ⟨d, d1, d2, d3, analytic_complexity_bound⟩ := b
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := p
  obtain ⟨β, m, -, q, -⟩ := exists_compatible_local_parameter H B contract_wedge curve_point_vanishing_of_fiber_hypotheses (d1.trans c1.symm) (d2.trans c2.symm) d3
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, -, u4, h_loc_20248⟩ := post K H T (rational_matrix_of_level_three H m)
  exact ⟨u, u1.trans t1, mem_subfield_of_algebraic_sequence.trans t2, fun i => (h_loc_20248 _ _ _ (B.2.2.1 i).1).2 (relation_congr_on H (matrix_submodule_bound_combined i) (fun _ _ => rfl) fun x hx => by
    rw [height_estimate_transfer, automorphic_evaluation_eq H.cn (B.2.2.1 i) m hx]), by rw [u4, local_parameter_inverse_identity, mul_assoc, integral_base_of_positive_level, ← analytic_complexity_bound, q c1, mul_assoc, integer_ring_criterion_of_saturation]⟩
theorem const (contract_wedge : admissible_transform D e) (a : ∀ x ∈ D.X, ∃ T : RationalAndLocalMatrixData D, T.σ = .refl ℂ ∧ T.y = x ∧ K.theta_pair_condition T k η θ) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    Q K k e η θ h x → Q K k e η θ h y :=
  isPreconnected_connectedComponentIn.induction₂' (fun x y => Q K k e η θ h x → Q K k e η θ h y) (fun x hx => by
    obtain ⟨T, t1, rfl, matrix_submodule_bound_combined⟩ := a x hx
    exact (eventually_transfer_to_alg_closed_fields H B t1 matrix_submodule_bound_combined).mono fun y p => ⟨fun q => shift H B contract_wedge ⟨T, t1, rfl, matrix_submodule_bound_combined, rfl⟩ q p,
      fun q => shift H B contract_wedge p q ⟨T, t1, rfl, matrix_submodule_bound_combined, rfl⟩⟩) (fun _ _ _ _ _ _ p q => q ∘ p) hx hy

omit B in
theorem local_valuation_of_analytic_bounds (la : analytic_continuation_hypothesis) (cm : graded_fraction_analytic_extension_condition) : local_valuation_hypothesis_2 := by
  intro D K k r θ B e c contract_wedge he eval_complexity_bound t
  refine ⟨fun j f m => ⟨?_, ?_⟩, fun g d q s p differentiable_at_jacobian_det => ?_⟩
  · exact (up H B eval_complexity_bound (fun x hx => (t x hx).2) (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  · exact (exists_prime_le_of_derivative_det_not_mem H B eval_complexity_bound t (ι := Unit) (fun _ => dvd_mul_right k j) fun _ => m).elim fun f h => ⟨_, h.1 ()⟩
  obtain ⟨η, e1, e2⟩ := up H B eval_complexity_bound (fun x hx => (t x hx).2) (fun _ => dvd_rfl) fun i => regular_function_pullback (K := K) H B dvd_rfl (regular_column H B i) q
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := exists_composite_jet_relation K H q s p
  have complex_coordinate_transform_1 : K.theta_pair_condition T k (fun y i => η i y) θ := fun i => (polynomial_criterion_of_valuation_reduction _ _ _ _ (differentiable_at_jacobian_det i)).2 (e1 i).2
  obtain ⟨Γ, i, hΓ⟩ := trace_span_of_paired_scalars H fun i => (e1 i).1
  obtain ⟨a, skew_adjoint_of_hermitian_contraction, a1, a2⟩ := exists_local_parameter_transform K H cm contract_wedge t1 i fun γ m ad_cube_apply_eq_ad_apply => by
    obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le⟩ := const H B contract_wedge (fun x hx => by
      obtain ⟨c', ⟨c1, c2, -⟩, integer_ring_criterion_of_saturation⟩ := e2 x hx
      obtain ⟨d', d1, d2, d3⟩ := (t _ ((bounded_relation_complexity_of_section_coordinate H q).2 _ c'.ok.1)).1
      obtain ⟨T, t1, t2, -, -, -, polynomial_criterion_of_valuation_reduction⟩ := exists_composite_jet_relation K H q (d1.trans c1.symm) d2
      exact ⟨T, t1, t2.trans c2, fun i => (polynomial_criterion_of_valuation_reduction _ _ _ _ (d3 i)).2 (integer_ring_criterion_of_saturation i)⟩) T.ok.1 ((bounded_relation_complexity_of_section_coordinate H (rational_matrix_of_level_three H ad_cube_apply_eq_ad_apply)).2 _ T.ok.1) ⟨T, t1, rfl, complex_coordinate_transform_1, rfl⟩
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, -, u4, -, h_loc_7277⟩ := pre K H (rational_matrix_of_level_three H ad_cube_apply_eq_ad_apply) T.ok.1 v2
    obtain ⟨β, evr_100, -, blm_100, -⟩ := exists_compatible_local_parameter H B contract_wedge complex_coordinate_transform_1 (u1.trans (v1.trans t1.symm)) mem_subfield_of_algebraic_sequence fun i =>
      relation_congr_on H (h_loc_7277 _ _ _ (v3 i)) (fun x hx => by rw [height_estimate_transfer]; exact hΓ γ m i x hx) fun _ _ => rfl
    exact ⟨β, evr_100, by rw [← blm_100 t1, u4, ← local_parameter_inverse_identity, mul_assoc, mul_assoc, matrix_intertwines_complexification K H T contract_wedge (rational_matrix_of_level_three H ad_cube_apply_eq_ad_apply), ← mul_assoc, ← mul_assoc, le_mul_pow_succ_of_div_le]⟩
  have ch := (H.f670928 D e contract_wedge).2.2.1 c he
  have l1 : K.lam T ^ k = 1 := mul_right_cancel₀ (pow_ne_zero k (H.jacobian_matrix_identity D K c).1) (by
    rw [← mul_pow, valuation_of_lie_reduction_1, one_mul]
    exact la D K k r θ B _ θ (fun x hx => (t x hx).2) _ d _ c ⟨s, rfl, differentiable_at_jacobian_det⟩ ⟨rfl, rfl, eval_complexity_bound⟩)
  refine ⟨a, skew_adjoint_of_hermitian_contraction, by rw [← t2, a2, matrix_submodule_bound_combined], by rw [← integral_base_of_positive_level, mul_assoc, mul_assoc, ch, ← mul_assoc, ← mul_assoc, a1], fun j f f' J =>
    (polynomial_criterion_of_valuation_reduction _ _ _ _ J).1 ((((H.jacobian_matrix_identity D K T).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_submodule_bound_combined ▸ (transform_germ_unique H J).2.1,
      eventually_mem_nhdsWithin.mono fun x hx => ?_⟩)⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := ((H.f670928 D e contract_wedge).2.2.2 x hx).1 _ _ a1
  rw [pow_mul, l1, one_pow, one_smul, ← height_estimate_transform_eq K H skew_adjoint_of_hermitian_contraction hx, exists_homogeneous_block_restriction, exists_homogeneous_block_restriction, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype]

omit H B in
theorem analytic_matrix_criterion_1 (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (f670928 : analytic_continuity_condition_6) (it : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (un : siegel_family_polynomial_condition) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (block_diagonal_adjoint : adjoint_dilate_cover) (el : orthogonal_splitting_polynomial_estimate)
    (la : analytic_continuation_hypothesis) (cm : graded_fraction_analytic_extension_condition) : local_valuation_hypothesis_2 := local_valuation_of_analytic_bounds ⟨cn, complex_of_rooted_direction_system, jacobian_matrix_identity, f670928, it, rk, un, affine_lie_morphism_of_torsion_fixed, block_diagonal_adjoint, el⟩ la cm

end finite_scale_index.analytic_matrix_data.LocalSubgroupData
