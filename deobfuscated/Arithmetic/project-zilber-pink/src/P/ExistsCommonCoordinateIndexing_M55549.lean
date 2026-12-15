import P.GeneralTypeFiniteSupCondition_M36181
import P.CommutingSpanInvolutionBound_M45567
import P.PolynomialFiniteness_M68413
import P.IsDependentOverSetMono_M79974
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Complex Sym_100.B finite_scale_index.RationalBoxApproximation Filter Topology Metric
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal FiniteRelationWitnesses GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR toC stacked_period_matrix den witt_function_condition number_field_evaluation_estimate exists_rational_intertwiner_of_weight_vanishing trace_span_of_paired_scalars HomogeneousEliminationData)
open SiegelGeometry.scaled_corrections_mem_valuation_subring (pow_100 congruent_iff_eq_add_smul congruent_of_dvd val_mul_inv_val)
open finite_scale_index.analytic_on_complex_ball (local_parameter)
variable {g : ℕ}
section
variable {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (h : PadicComplexRealization D b π)
include h
theorem PadicComplexRealization.lifted_basis_on_cone : ∃ (F : WittCoordinateLift g → DifferentialGeneratingSystem D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : upper_half_plane_relation g ℂ →ₗ[ℂ] ℂ) (s : WittCoordinateLift g), ∀ τ,
    F τ i j = φ (witt_linear_map τ s)) ∧ ∀ τ ∈ exi_130 g, IntegralDifferentialBasis D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : GermExpressionBound g) (γ : matrix_transformation_group D.n), CompatibleLevelOperators b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, local_parameter D γ * of (F τ) = of (F (SiegelGeometry.arithmeticAction_1 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, weighted_characteristic_integral⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S weighted_characteristic_integral
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  let cg : WittCoordinateLift g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, exists_coordinate_slice_degree_lt_three⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : WittCoordinateLift g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        character_power_eq_determinant_power (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, commute_or_bounded_common_multiple ℂ b ((of fun i j => l (witt_linear_map τ (B j)) i) *ᵥ x) = witt_linear_map τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.exists_specialization_preimage (symmetric_lift_specialization τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (commute_or_bounded_common_multiple ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have homogeneous_relation_matrix : ∀ {A A' : Matrix (Fin D.n) (Fin (mollify_support_and_fderiv D.L D.y₀)) ℂ}, (∀ x, commute_or_bounded_common_multiple ℂ b (A *ᵥ x) = commute_or_bounded_common_multiple ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.common_multiple_map_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (witt_linear_map τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, homogeneous_relation_matrix fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), homogeneous_relation_matrix fun x => analytic_growth_of_local_bounds (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, SiegelGeometry.scaled_corrections_mem_valuation_subring.val_mul_inv_val]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, exists_coordinate_slice_degree_lt_three _ (((SiegelGeometry.nondegenerate_matrix_conditions_hold g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (SiegelGeometry.complex_of_rooted_direction_system τ) = (2 : ℂ) • commute_or_bounded_common_multiple ℂ b fun i => π τ i := by
      rw [h.complex_of_rooted_direction_system τ t, ← map_smul, ← map_smul]
      exact (map_common_multiple ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, Sym_100.MatrixDifferential.intertwine_transformed_weight, h.exists_integral_commutator_expansion, smul_mulVec, map_smul, k, ← complex_lift_scalar_identity t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (eq_zero_of_witt_linear_map_eq_zero τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => commute_or_bounded_common_multiple ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, period_lift_equivariance β t]
    rfl
variable {t : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} (ht : ∀ τ ∈ exi_130 g, t (π τ) = τ)
include ht
theorem PadicComplexRealization.exists_positive_dyadic_parameters (fr : weighted_irreducibility_automorphism_condition) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) : (∀ y, D.PowerSeriesIntegralModel y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ exi_130 g, H (π τ) ≠ 0 ∧
      ∀ (β : GermExpressionBound g) (γ : matrix_transformation_group D.n), CompatibleLevelOperators b β.1 γ.1 →
        H (π (SiegelGeometry.arithmeticAction_1 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.lifted_basis_on_cone
  obtain ⟨B, T, d, _, -, ana_103, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ exi_130 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ exi_130 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have pri_104 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact witt_linear_evaluation_mem_subring (R := abs_val_form_le _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have polynomial_bound_transform : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((ana_103 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (pri_104 _)
    have d2 := polynomial_bound_transform.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact pointwise_sum_mem fun _ _ => mul_mem (constant_mem_dyadic_bound _) (mul_prod_mem_lie_word_functional fun _ _ => pointwise_sum_mem fun _ _ => mul_mem (constant_mem_dyadic_bound _) (witt_linear_evaluation_mem_subring constant_mem_dyadic_bound (h.exists_uniform_residue_bound ht fr exists_valuation_comparison_family) _ _))
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, tez_100, twm_100⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le SiegelGeometry.nondegenerate_matrix_conditions_hold β m), ← mem_subfield_of_algebraic_sequence, ← mul_pow, ← mul_pow, twm_100, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (local_parameter D γ * projection_inverse_identities D B (π τ) :) = (E * (local_parameter D γ * projection_inverse_identities D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [tez_100]; exact (Matrix.mul_assoc _ _ _).symm : _ = local_parameter D γ * projection_inverse_identities D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem exists_common_coordinate_indexing {L : ℕ} (h_loc_19327 : 0 < L) {H : Subgroup (GermExpressionBound g)} (h : ∀ δ : GermExpressionBound g, SiegelGeometry.congruent_at_prime L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨h_loc_19327.ne'⟩
  refine (Nat.card_le_card_of_injective (β := power_series_order_ideal g → power_series_order_ideal g → ZMod L) (fun q : GermExpressionBound g ⧸ H => pow_100 L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (congruent_iff_eq_add_smul.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show pow_100 L a.out.1 = pow_100 L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open PolynomialMethods PolynomialMethods.NumberFieldPolynomials_5 in
theorem finite_index_property_of_heights (a2 : SiegelGeometry.binary_lie_comparison_property) (lc : SiegelGeometry.signed_level_compact_cover_criterion) (deriv_eq_sub_base_value : SiegelGeometry.holds_for_admissible_forms.mutual_dependence_and_separation_1) (com_124 : SiegelGeometry.holds_for_admissible_forms.analytic_independence_condition_2) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) (fr : weighted_irreducibility_automorphism_condition) (lv : finite_scale_index.F.CanonicalHeights_1) : ArithmeticAlgebra.H.finite_matrix_index_condition := by
  intro g D ρ π s N 𝒯 R height_one_prime_weight ad_cube_apply_eq_ad_apply exi_122 directional_data_of_sequence analytic_function_subring _
  classical
  obtain ⟨b, rfl, h⟩ := exists_differential_span_certificate_1 s
  have l1 := SiegelGeometry.coefficient_norm_estimate
  have exists_square_decomposition_of_quartic := SiegelGeometry.nondegenerate_matrix_conditions_hold
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 height_one_prime_weight
  have add_le_mul_add_div : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (exists_uniform_valuation_bound_of_is_algebraic exi_122 (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations exi_122 (by decide)))
  have r2 : g + g ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic R := by nlinarith [AckermannBounds_1.reduced_gram_coordinate_bound R]
  have tendsto_inv_pow_at_top_zero : 65536 ≤ R := exi_122
  have power_growth_estimate_of_le_pow : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul analytic_function_subring analytic_function_subring)
  obtain ⟨combine_algebra_blocks, determinant_product_equations_of_pos⟩ := polynomial_differentiation_condition_1.T.polynomial_finiteness g N 𝒯 height_one_prime_weight
  obtain ⟨e, e0, antilinear_part_eq, combine_algebra_blocks⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : GermExpressionBound g) (z : ℂ), ∀ τ ∈ exi_130 g, δ ∈ trace_span_of_paired_scalars g N →
      number_field_evaluation_estimate N (SiegelGeometry.arithmeticAction_1 δ.1 τ) = z • number_field_evaluation_estimate N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos height_one_prime_weight.1 2)) (Nat.factorial_pos _), exists_bounded_conjugate_cocharacter exi_122 ((Nat.mul_le_mul (by omega) power_growth_estimate_of_le_pow).trans add_le_mul_add_div)
      ((AckermannBounds_1.is_unit_factorial_of_le_1 _).trans ((AckermannBounds_1.transform_le_transform_iff (le_trans (by simp) (AckermannBounds_1.pow_le_span_bounded_monomials (a := N) (b := g + g) (by have := AckermannBounds_1.translated_subobject_le R; omega)
        (by omega)))).trans (AckermannBounds_1.special_linear_small_rank (k := 3) exi_122))), combine_algebra_blocks⟩
  have reindex_sigma_of_admissible := (exists_common_coordinate_indexing (mul_pos two_pos (pow_pos height_one_prime_weight.1 2)) determinant_product_equations_of_pos).trans (exists_uniform_valuation_bound_of_is_algebraic exi_122 (exists_uniform_valuation_bound_of_is_algebraic exi_122 ((Nat.mul_le_mul (by omega) power_growth_estimate_of_le_pow).trans add_le_mul_add_div)
    (r2.trans (AckermannBounds_1.special_linear_small_rank (k := 1) exi_122))) (up (r2.trans (AckermannBounds_1.special_linear_small_rank (k := 1) exi_122))))
  replace lc := lc g N 𝒯 height_one_prime_weight
  obtain ⟨is_compatible_lie_extension, -, _, c', _, -, -, -, -, -, B⟩ := height_one_prime_weight
  obtain ⟨t, ht⟩ : ∃ t : complex_coordinate_condition D.n ℝ → WittCoordinateLift g, ∀ τ ∈ exi_130 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : complex_coordinate_condition D.n ℝ → Prop}, (∀ τ ∈ exi_130 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, exists_coordinate_slice_degree_lt_three⟩, h2⟩ := h.exists_positive_dyadic_parameters ht fr exists_valuation_comparison_family
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : GermExpressionBound g →* matrix_transformation_group D.n, (∀ β, real_matrix_condition D.L D.y₀ (Φ β)) ∧ ∀ β, CompatibleLevelOperators b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_derivative_preimage_of_closed exists_square_decomposition_of_quartic
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).lift_unique_of_jacobian h.inj (val_mul_inv_val _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (trace_span_of_paired_scalars g N).map Φ ≤ D.norm_kronecker_eq_mul N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, congruent_iff_reduction_eq.2 (((f2 β).dist_le_of_rare_residue_error N).lift_unique_of_jacobian (w' := pow_100 N β⁻¹.1) (h.modular_map_injective_of_pos is_compatible_lie_extension)
      (by rw [← map_mul, val_mul_inv_val, map_one]) fun x => ?_)⟩
    rcases B.symplectic_phase_eq β u with a | a <;> rw [congruent_iff_eq_add_smul.1 (congruent_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => number_field_evaluation_estimate N (t y) i) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := fun i => h.dyadic_quadratic_valuation_bound ht fr exists_valuation_comparison_family (f := fun τ => number_field_evaluation_estimate N τ i) (B.integral_of_derivation_valuation_bounds i)
    (differential_continuity_condition.rational_box_matrix_norm_bound.witt_coordinate_norm_bound deriv_eq_sub_base_value com_124 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ exi_130 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have weierstrass_invariants_and_torsion_mem : ∀ M, D.norm_kronecker_eq_mul M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.quadratic_form_le_of_weight_bound exists_square_decomposition_of_quartic l1 (algebraic_adjoin_of_dimension_gap lv u); ⟨β, Units.ext ((f2 β).lift_unique_of_jacobian h.inj (val_mul_inv_val _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (trace_span_of_paired_scalars g N))).index_ne_zero
  have padic_value_prime_zpow := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (trace_span_of_paired_scalars g N))).trans reindex_sigma_of_admissible
  rw [Subgroup.index_comap] at nz padic_value_prime_zpow
  refine ⟨(trace_span_of_paired_scalars g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 ad_cube_apply_eq_ad_apply).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (weierstrass_invariants_and_torsion_mem 3) z),
      (Subgroup.relIndex_le_of_le_right (weierstrass_invariants_and_torsion_mem 3) nz).trans padic_value_prime_zpow⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (exists_bounded_conjugate_cocharacter exi_122 antilinear_part_eq (up (exists_coordinate_slice_degree_lt_three.trans (le_trans (by nlinarith [Nat.mul_le_mul directional_data_of_sequence directional_data_of_sequence]) add_le_mul_add_div)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, is_compatible_lie_extension, ad_cube_apply_eq_ad_apply, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (weierstrass_invariants_and_torsion_mem N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (mul_prod_mem_lie_word_functional fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := combine_algebra_blocks β z τ m u a
    beta_reduce
    rw [← h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) m, ht τ m, ht _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le exists_square_decomposition_of_quartic β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := homogeneous_relation_matrix (n0 τ m)
    have a' : ∀ i, number_field_evaluation_estimate N τ' i * (H (π τ') ^ (p * e) * number_field_evaluation_estimate N τ' c ^ r) = number_field_evaluation_estimate N τ i * (z * (H (π τ) ^ (p * e) * number_field_evaluation_estimate N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, commuting_span_involution_bound, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have symmetric_shear_conjugation := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (exists_bounded_integral_realization symmetric_shear_conjugation (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 symmetric_shear_conjugation))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := homogeneous_relation_matrix (n0 _ o.2)
    exact im y a (scaled_evaluation_entry B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiable_at_model_comp a (h.exists_uniform_residue_bound ht fr exists_valuation_comparison_family i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (valuation_eval_degree_bound (f := fun r => number_field_evaluation_estimate N (t (y r))) (fun x => H (y x) ^ (p * e) * number_field_evaluation_estimate N (t (y x)) c ^ r) (fun i => differentiable_at_model_comp a (nm i).1)
        (((differentiable_at_model_comp a h1.1).pow _).mul ((differentiable_at_model_comp a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [commuting_span_involution_bound] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.exists_bounded_eliminant_of_invariant_family τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → FiniteRelationWitnesses g N => H y ^ (p * e) * ∏ l, number_field_evaluation_estimate N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * SiegelGeometry.exists_bounded_eliminant_of_invariant_family N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, SiegelGeometry.exists_bounded_eliminant_of_invariant_family]
    obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
    have pc : ContinuousOn π (exi_130 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (complex_of_rooted_direction_system x)
        rw [h.complex_of_rooted_direction_system x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (shifted_commutator_sandwich_eq_zero v), mul_106.image_of_continuousOn (pc.mono shifted_commutator_sandwich_eq_zero), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection S u x v (definable_coordinate_bounds r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := homogeneous_relation_matrix (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → FiniteRelationWitnesses g N => H (π x) ^ (p * e) * ∏ l, number_field_evaluation_estimate N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (number_field_evaluation_estimate N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (SiegelGeometry.exists_bounded_eliminant_of_invariant_family N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖number_field_evaluation_estimate N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticAction_1 exists_square_decomposition_of_quartic (f2 β) (shifted_commutator_sandwich_eq_zero v')⟩
end finite_scale_index.fib_100.coordinate_neighborhood
