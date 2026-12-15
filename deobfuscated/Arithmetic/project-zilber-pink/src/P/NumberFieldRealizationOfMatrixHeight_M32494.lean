import P.PairedRepresentationBounds_M36061
import P.BilinearOperationBound_M64573
import P.OrthogonalParitySystem_M65898
set_option autoImplicit false
noncomputable section
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem field_bound_of_matrix_estimates : Ext → symmetric_matrix_trace_reduction → bounded_witt_subspace_presentation → number_field_matrix_condition_39 → relative_derivation_of_matrix_difference → matrix_embedding_hypotheses := by
  intro E hO hR hS hK g r R₀ h_loc_15100 hg hr
  obtain ⟨h_mem_1919, unit_subspace, hO⟩ := hO r R₀ h_loc_15100 hr
  obtain ⟨nat_matrix_to_real, transform_root_certificate, hR⟩ := hR g r R₀ h_loc_15100 hg hr
  obtain ⟨cS, coordinate_weight_family, hS⟩ := hS g r R₀ h_loc_15100 hg hr
  have evr_100 := cardinality_bound_function_condition.analytic_at_matrix_of.pow nat_matrix_to_real
  have blm_100 := ((cardinality_bound_function_condition.const 2).mul (cardinality_bound_function_condition.analytic_at_matrix_of.pow h_mem_1919)).mul (evr_100.mul evr_100)
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := (((((cardinality_bound_function_condition.const 2).mul blm_100).mul blm_100).add ((evr_100.add (cardinality_bound_function_condition.const 2)).pow cS)).add cardinality_bound_function_condition.analytic_at_matrix_of).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 11) h_loc_15100 (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  clear evr_100 blm_100
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, core_condition_22, linear_independence_eq, analytic_compatibility⟩ := E.scaled_det_eq_of_mem_span
  obtain ⟨D₀, χ, h_arg_9822, h_arg_607, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, Ana_100, pj, hB⟩ := hR (local_component_lifting T) mm.src.2 B Y t.2.2.1 fun w h => map_scalar_extension_mem (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (exists_positive_trace_ratio w)) _ (fun a x => by
      have := map_mem_matrix_span (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul] at this) _ (((analytic_compatibility g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_loc_10035, B', add_lt_of_lt_1, st, s1, s2, hB'⟩ := hS (local_component_lifting T') mm.tgt.2 D P' pj'
  obtain ⟨map_zeta_ratio_inv_action, k⟩ := conjugate_lift_matrix_comparison E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_arg_9822.ne'
  have hq : ∀ X : IteratedIdealBounds r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_matrix_base_change_mem (K := ℚ) (ho ℚ X x)
  have generated_algebra_1 : ∀ X : IteratedIdealBounds r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have auxiliary_polynomial_substitution_1 : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℚ, (tensor_power_pairing ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, ThetaLevelHypotheses D P' a → ThetaLevelHypotheses D P' b → tensor_power_pairing ℚ a b ∈ L := fun a b x y =>
    generated_algebra_1 _ (auxiliary_polynomial_substitution_1 a b) fun i j => map_zeta_ratio_inv_action _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, add_le_mul_add_div⟩ : ∃ pr : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] is_admissible_matrix.is_projective_tensor_power g r ℚ, (∀ w, ThetaLevelHypotheses D P' (pr w)) ∧
      (∀ w, exists_ball_eventually_regular (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, polynomial_ideal_point_set_condition 1 w → polynomial_ideal_point_set_condition D (pr w) :=
    ⟨(D : ℚ)⁻¹ • exists_ball_eventually_regular (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact theta_level_of_polynomial_map pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, exists_ball_eventually_regular P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact map_regular_specialization (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (analytic_compatibility g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, exists_torus_unipotent_conjugate⟩ := symmetric_period_translation E (one_mem _) p hs mm.tgt
  have exists_alg_equiv_of_fixed_values := (linear_independence_eq g r _ (group_condition_of_symmetric E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : upper_half_plane_relation g ℚ) = 1 from galois_equivariant_correspondence_growth.G.matrix_base_change_one, Matrix.one_mul] at v1 exists_torus_unipotent_conjugate
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 p s) T' = T₁ at hw n₁ v1 exists_torus_unipotent_conjugate exists_alg_equiv_of_fixed_values
  have a₁ := ((core_condition_22 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (analytic_compatibility g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, wed_100, hss⟩ := ((analytic_compatibility g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, bounded_aeval_of_common_denominator (c : ℚ) 0 (v + (c : ℚ) • p) (X + tensor_power_pairing ℚ p v + (2 * c : ℚ) • s) ∈ is_admissible_matrix.subobject_of_weighted_submodule T₁ →
      bounded_aeval_of_common_denominator (c : ℚ) 0 v X ∈ witt_lie_lift ⊥ T' := fun c v X h => (exists_alg_equiv_of_fixed_values _).2 (by
    rw [common_denominator_conjugate E (one_mem _) p hs c galois_equivariant_correspondence_growth.G.zero_family_of_tendsto_at_top]
    simpa [block_sum_eq_reindex_1, witt_lie_lift] using le_sup_left (b := bounded_doubled_coordinates g ⊥) h)
  have h_loc_23199 : analytic_composition_bound (is_admissible_matrix.subobject_of_weighted_submodule T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1)) := fun v h => (hB' v).2 (theta_level_iff_smul.2
    (sub_eq_zero.1 (Matrix.ext fun i j => rat_eq_zero_of_all_dvd fun N is_compatible_lie_extension => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-tensor_power_pairing ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mem_zero_block_iff E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N is_compatible_lie_extension
      obtain ⟨x, hx⟩ := (ideal_point_iff_norm_bounds.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : ana_101 (is_admissible_matrix.subobject_of_weighted_submodule T₁) ≤ L := fun S h => generated_algebra_1 S (t₁.2.1 S h) fun i j => rat_eq_zero_of_all_dvd fun N is_compatible_lie_extension => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mem_zero_block_iff E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N is_compatible_lie_extension
    simpa using e _ (hχ i j).2.2.2
  have symmetric_shear_conjugation := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [bilinear_self_eq_zero, quotient_curve_label] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at symmetric_shear_conjugation
  obtain ⟨w, weighted_idempotent_presentation⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have exists_diagonalizing_matrix : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← weighted_idempotent_presentation, map_sub]; abel
  have iterated_directional_deriv : polynomial_ideal_point_set_condition D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := symmetric_shear_conjugation 1 one_pos
    have := ((hb.galois_prime_set_estimate pj.1 (one_dvd _)).fg_adjoin_and_is_transcendence_basis (add_le_mul_add_div b hb)).add ((hz.hol_100 pj.1).galois_prime_set_estimate pj.1 (by simp))
    nth_rewrite 1 [exists_diagonalizing_matrix b z 1 e] at this
    simpa using this
  have block_diagonal_sum := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, residue_coordinate_1⟩ : ∃ X, -((2 : ℚ) • s) + tensor_power_pairing ℚ (-p) w = X := ⟨_, rfl⟩
  have product_mem_shifted_level : X.IsSymm := residue_coordinate_1 ▸ (hs.smul _).neg.add (auxiliary_polynomial_substitution_1 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_loc_8828 : polynomial_ideal_point_set_condition (D * D) Ω := eΩ ▸ ideal_point_iff_norm_bounds.2 ⟨block_diagonal_sum, fun i j => by
    obtain ⟨q, q0, V, polynomial_eval_at_point⟩ := exists_matrix_denominator (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := symmetric_shear_conjugation q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.galois_prime_set_estimate block_diagonal_sum (one_dvd _)).add ((((polynomial_ideal_point_set_condition.int V).bilinear_operation_bound hz).hol_100 pj.1).galois_prime_set_estimate block_diagonal_sum (by simp))).fg_adjoin_and_is_transcendence_basis
      (iterated_directional_deriv.bilinear_operation_bound (add_le_mul_add_div b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + tensor_power_pairing ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • tensor_power_pairing ℚ (V.map Int.cast) z - tensor_power_pairing ℚ w (pr b)) -
        tensor_power_pairing ℚ (pr (-p)) (pr b) := by
      rw [← residue_coordinate_1, polynomial_eval_at_point]
      exact eighth_power_derivation_relation (exists_diagonalizing_matrix b z q e) weighted_idempotent_presentation _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, map_zeta_ratio_inv_action _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, bounded_polynomial_projection, aeval_tower_eq_eval_map⟩ : ∃ c₀ : IteratedIdealBounds r ℚ, c₀.IsSymm ∧ polynomial_ideal_point_set_condition (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_loc_8828.hol_100 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X product_mem_shifted_level)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_loc_12205 := ((E.fr.hL2 g).2.1 γ).1
  have h_loc_12175 := SymplecticGroup.mem_iff'.1 h_loc_12205
  have exi_200 : IndicatorDecomposition h_loc_10035 B' L := ⟨add_lt_of_lt_1.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_loc_12205)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_loc_12205)] at y ⊢
    change tensor_pair_data _ _ ∈ L
    rw [pairing_mul_similitude (h_loc_12175.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, exists_invertible_orbit_representative⟩ := symmetric_period_translation E h_loc_12205 (exists_derivation_over_algebraic_extension γ.1 * -w) sc.neg mm.tgt
  have frame_residual : elliptic_quotient_parameter T' + arithmetic_analytic_parametrization_base_change ℝ (-w) ∈ extend_matrix_subspace ℝ (B'.comap (mulLeftLinearMap _ ℚ (exists_derivation_over_algebraic_extension γ.1))) := by
    have := add_mem (extend_matrix_subspace_mono h_loc_23199 wed_100) (map_mem_matrix_span (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show exists_positive_trace_ratio p = arithmetic_analytic_parametrization_base_change ℝ p from rfl, ← galois_equivariant_correspondence_growth.G.matrix_base_change_add, show p + pr (-p) = -w by rw [← weighted_idempotent_presentation]; abel] at this
  have bracket_quadratic_form_le : exists_positive_trace_ratio (exists_derivation_over_algebraic_extension γ.1 * -w) = toR (exists_derivation_over_algebraic_extension γ.1) * arithmetic_analytic_parametrization_base_change ℝ (-w) := galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_loc_10035, B', group_condition_of_symmetric E h_loc_12205 _ sc.neg, ideal_point_combination ((polynomial_ideal_point_set_condition.int γ.1).galois_prime_set_estimate bounded_polynomial_projection.1 (one_dvd _))
    (((polynomial_ideal_point_set_condition.int γ.1).mul iterated_directional_deriv.exi_106).galois_prime_set_estimate bounded_polynomial_projection.1 ⟨2 * D₀ * D, by ring⟩) bounded_polynomial_projection.exi_106,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨exi_200, finite_index_span_condition_mono s1 up, finite_index_span_condition_mono s2 up, finite_index_span_condition_mono t.2.2.2 (by omega)⟩, ((analytic_compatibility g r _ n₂).2.1 _ _ _ exi_200).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact add_lt_of_lt_1, ?_, ?_⟩⟩
  · rw [v2, bracket_quadratic_form_le, ← Matrix.mul_add]
    exact map_scalar_extension_mem (mulLeftLinearMap _ ℝ (toR (exists_derivation_over_algebraic_extension γ.1))) _ (fun a x => by
      have := map_mem_matrix_span (K := ℝ) (U := B') (A := exists_derivation_over_algebraic_extension γ.1 * a) x
      rwa [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul] at this) _ frame_residual
  · have evr_100 : tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ (pr (-p))) (elliptic_quotient_parameter T' + arithmetic_analytic_parametrization_base_change ℝ (-w)) ∈ extend_matrix_subspace ℝ L := map_scalar_extension_mem (tensor_power_pairing ℝ _) _
      (fun a x => matrix_base_change_compatible (K := ℝ) _ a ▸ map_mem_matrix_span (bL _ a (r1 _) ((hB' a).1 x))) _ frame_residual
    have blm_100 := add_mem (extend_matrix_subspace_mono lL hss) (galois_equivariant_correspondence_growth.G.mem_extended_matrix_subspace.2 (add_mem (map_mem_matrix_span (K := ℝ) aeval_tower_eq_eval_map) (Submodule.smul_mem _ (2 : ℝ)⁻¹ evr_100)))
    have def_100 : bilinear_operation_bound (toR (exists_derivation_over_algebraic_extension γ.1) * arithmetic_analytic_parametrization_base_change ℝ (-w)) (toR (exists_derivation_over_algebraic_extension γ.1) * elliptic_quotient_parameter T') = tensor_power_pairing ℝ (arithmetic_analytic_parametrization_base_change ℝ (-w)) (elliptic_quotient_parameter T') :=
      (pairing_mul_similitude (k := 1) (by
        have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) h_loc_12175
        rw [galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul, galois_equivariant_correspondence_growth.G.matrix_condition_base_change_mul, galois_equivariant_correspondence_growth.G.base_change_symplectic_form] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [exists_invertible_orbit_representative, bracket_quadratic_form_le, def_100, eighth_power_derivation_identity weighted_idempotent_presentation residue_coordinate_1, ← add_assoc, ← exists_torus_unipotent_conjugate]
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem matrix_condition_base_change_mul matrix_base_change_smul matrix_base_change_sub base_change_symplectic_form lie_of_predicate ad_mem_of_mem_derivation_residue coordinate_subspace_2 rational_matrix_size_bound lie_subspace_period_condition DifferentialGeneratingSystem left_mul_linear_map mem_theta_addition_law_iff matrix_condition_pow_zero)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem number_field_realization_of_matrix_height (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (card_budget_le : analytic_continuation_condition_4) : Ext → matrix_height_condition_6 → bounded_power_series_subring → number_field_realization_condition := by
  intro E hS hD g r R₀ hR hg hr
  have F : DifferentialGeneratingSystem := ⟨E.fr.coefficient_norm_4, E.fr.hL2, E.scaled_det_eq_of_mem_span.1, E.scaled_det_eq_of_mem_span.2.1, E.scaled_det_eq_of_mem_span.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.2.1, E.scaled_det_eq_of_mem_span.2.2.2.2.2.1, algebra_identity_eq_1, card_budget_le⟩
  obtain ⟨cS, coordinate_weight_family, hS⟩ := hS g R₀ hR hg
  have coordinate_components_invariant_1 := (((labeled_family_agreement.const (Fintype.card (power_series_order_ideal g))).add labeled_family_agreement.exists_rescaled_parameter_bounds).add (((labeled_family_agreement.analytic_at_matrix_of.pow 2).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow cS)).add labeled_family_agreement.analytic_at_matrix_of
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((coordinate_components_invariant_1.pow 9).add (((labeled_family_agreement.exists_rescaled_parameter_bounds.mul coordinate_components_invariant_1).mul coordinate_components_invariant_1).mul ((labeled_family_agreement.exists_rescaled_parameter_bounds.mul labeled_family_agreement.analytic_at_matrix_of).mul labeled_family_agreement.analytic_at_matrix_of))).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 1) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun X T m ⟨γ, N, hγ, hN, matrix_reduction_of_auxiliary_bounds⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_loc_12375, cont_diff_at_smul_fderiv_apply, eval_product_coeff_relation, e0, C⟩ := exists_orthogonal_parity_idempotent E F (F.arithmetic_action_invariant_transform m hγ).1 matrix_reduction_of_auxiliary_bounds
  obtain ⟨k, group_preserves_bilinear_form, α, s, ⟨D, A, padic_field_derivation, Ana_100, extend_rational_matrix_algebra, eA⟩, e⟩ := hS _ ε cont_diff_at_smul_fderiv_apply eval_product_coeff_relation C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le group_preserves_bilinear_form
  have dg : (diagonal fun i : power_series_order_ideal (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← sum_embedded_identities k g₁, mul_add, mul_up_of_intertwines (diagonal_mul_reindex _ _), mul_up_of_intertwines (diagonal_mul_reindex _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans up_zero) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (power_series_order_ideal (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_arg_1948, B₁, eT, t, r1⟩ := symplectic_block_intertwining E F hD (P := P) C s e padic_field_derivation
    (rational_matrix_size_bound.up (show rational_matrix_size_bound ((N ^ 2 + 2) ^ cS) _ from ⟨A, extend_rational_matrix_algebra, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := group_condition_of_symmetric E s (0 : is_admissible_matrix.is_projective_tensor_power _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, rel_index_bound_and_finite_cover α 0 0 * β * exists_derivation_over_algebraic_extension γ.1,
    _, T₀, m₀, T₁, m₁, h_arg_1948, B₁, _, matrix_projector_formulas_mul (matrix_projector_formulas_mul p pβ) (F.exists_coordinate_slice_degree_lt_three hγ),
    ((ideal_point_combination ⟨padic_field_derivation, A, eA⟩ (ideal_point_zero padic_field_derivation) (ideal_point_zero padic_field_derivation)).mul h_loc_12375).mul (polynomial_ideal_point_set_condition.int γ.1), ?_, ?_, submodule_condition_mono t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : upper_half_plane_relation 0 ℚ) 0, up_zero, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have is_compatible_lie_extension := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have eventually_zero_of_wronskian_eq_zero := is_compatible_lie_extension.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change upper_half_plane_action _ T = _
    rw [((F.number_field_polynomial_data_2 _ r T m).2.2.2 _ (F.exists_coordinate_slice_degree_lt_three hγ)).2.2 _ (matrix_projector_formulas_mul p pβ), ← F.arithmetic_action_block_formula,
      ((F.number_field_polynomial_data_2 _ r _ (F.arithmetic_action_invariant_transform m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end is_admissible_matrix.PointedDifferentialAlgebra
end
section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem galois_estimate_of_modular_bounds : Ext → polynomial_atlas_evaluation_condition → integral_differential_tensor_lattice → number_field_matrix_descent → matrix_embedding_hypotheses → bounded_power_series_subring → number_field_realization_condition → upper_half_plane_action_complexity_bounds → matrix_integrality_hypotheses → finite_matrix_span_condition_1 → galois_equivariant_correspondence_growth.polynomial_lift_relation_bound := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, combine_algebra_blocks, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.field_tower_polynomial_criterion.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, modular_value, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! coordinate_field_const transform_root_certificate hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! extension_set_of_finset bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! differential_coefficient_eval bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, evr_100, h1⟩ : ∃ c1 ≤ PolynomialMatrix_4.E 13 R₀, ∀ a ≤ g, coordinate_field_const a + extension_set_of_finset a + differential_coefficient_eval a + cH + Fintype.card (is_admissible_complex_matrix a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := transform_root_certificate a ha
      have deformed_anticommutator := bL a ha
      have cubic_parameter_bound := bQ a ha
      have delta_le_initial_mul_pow_two := ha.trans hg
      exact (PolynomialMatrix_4.con_101 (k := 12) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))⟩
  have self_adjoint_lie_projection_reindex := (labeled_family_agreement.analytic_at_matrix_of.add labeled_family_agreement.exists_rescaled_parameter_bounds).pow cN
  have coordinate_condition_comp := (self_adjoint_lie_projection_reindex.add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c1
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := ((((labeled_family_agreement.const c1).mul (coordinate_condition_comp.mul (coordinate_condition_comp.add labeled_family_agreement.tendsto_of_flat_valuation_transfer))).add (coordinate_condition_comp.mul coordinate_condition_comp)).add
    ((((self_adjoint_lie_projection_reindex.mul coordinate_condition_comp).add ((coordinate_condition_comp.add self_adjoint_lie_projection_reindex).add (((labeled_family_agreement.tendsto_of_flat_valuation_transfer.add labeled_family_agreement.analytic_at_matrix_of).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c1))).add labeled_family_agreement.exists_rescaled_parameter_bounds).pow c1)).differential_elimination_bound (PolynomialMatrix_4.con_101 (k := 13) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
  clear transform_root_certificate bL bQ bN modular_value evr_100
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, fun X T k _ y log_product_ratio_le_matrix_bound hT bounded_complexity_of_uniform_implication => ?_⟩
  clear eval_eq_zero_of_aeval_eq_zero_of_indep hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, Ana_100, eα, t, ad, wed_100, ins⟩ := hN X T hT.1 bounded_complexity_of_uniform_implication
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, g_of_lefschetz_and_symmetric_operators⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, h_arg_3891⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, h_arg_13091⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change upper_half_plane_action α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, complex_transform, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad wed_100
  have := p₂.2.1
  have := exists_extension_matrix_data k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl Ana_100 (by omega)
  have mem_subfield_of_algebraic_sequence := up X Y (coordinate_field_const g₁) le_rfl le_rfl (by omega)
  have hX := (hc X log_product_ratio_le_matrix_bound).2
  beta_reduce at hX
  have vanish_of_mul_vec_eq_zero : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 mem_subfield_of_algebraic_sequence vanish_of_mul_vec_eq_zero hX1
  refine ⟨g₀, by omega, T₀ + idempotent_glue_mul g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_loc_7208 𝔲 Z hu z exists_alg_equiv_of_fixed_values h_arg_10742 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ coordinate_field_const g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have frame_residual := ht_nonneg_of_number_field y
    have a := ((h0.1 _ _).2.2.2 k y (coeff_ne_zero_of_det_transform (combine_algebra_blocks _ r M _ _ g_of_lefschetz_and_symmetric_operators) hT.1) hT.2.2).1
    have a₁ : complex_vector_height (co M (derivative_transformed_section T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : complex_vector_height (co M (T₀ + idempotent_glue_mul g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (is_admissible_complex_matrix g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (coeff_ne_zero_of_det_transform (combine_algebra_blocks _ r M _ _ h_arg_3891) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (is_admissible_complex_matrix g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have ScaledDerivationConditions := bounded_lift_nonneg nb
  obtain ⟨n₁, s1, s2, mul_vec_eq_zero_of_det_ne_zero, -⟩ := shift E m₁ complex_transform.neg
  have h_loc_9302 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S complex_transform
  have h_loc_22710 : is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) (T₁ + idempotent_glue_mul g₁ (-S)) := ((E.scaled_det_eq_of_mem_span.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ wed_100, by rwa [mul_vec_eq_zero_of_det_ne_zero, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_loc_11205⟩ := gc _ r M M0 g_of_lefschetz_and_symmetric_operators.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_arg_7494⟩ := gc _ r M M0 h_arg_3891.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_arg_13091.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) _ n₁
  obtain ⟨γ, h_loc_2410, h_loc_20501, rfl⟩ := exists_filtered_matrix_element E (combine_algebra_blocks _ r M _ _ g_of_lefschetz_and_symmetric_operators) h_loc_11205 exists_alg_equiv_of_fixed_values
  obtain ⟨γ₀, h_arg_4433, h_arg_4538, e₀⟩ := exists_filtered_matrix_element E (combine_algebra_blocks _ r M _ _ h_arg_3891) h_arg_10742 h_arg_7494
  have h_loc_7935 := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ h_arg_4433 projector_formulas_one h_arg_4538 (scaled_corrections_mem_valuation_subring.extension_map_one ▸ polynomial_ideal_point_set_condition.int 1) (orthogonal_splitting_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_loc_7935
  obtain ⟨finite_index_system_data, mk₂, -⟩ := ((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ (((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (coefficient_bound_of_algebraic_independence r)
  change ConjugateLiftConditions σ (derivative_transformed_section _ _) (derivative_transformed_section _ _) _ at mk₂
  rw [h_loc_9302, ← eα] at mk₂
  obtain ⟨β, pβ, transcendence_basis_specialization_step, eβ⟩ := g2 _ r σ T U _ u finite_index_system_data α pα mk mk₂
  obtain ⟨u', -, valuation_int_eq_one_of_not_dvd_1⟩ := ((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_loc_10035, B', h_arg_2796, h_arg_6847, h_arg_12389, t', add_lt_of_lt_1⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t h_loc_22710
  obtain ⟨β₂, h_arg_12780, h_arg_8869, h_arg_8875⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_arg_2796 h_arg_6847
  have h_loc_23766 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ extension_set_of_finset g₁ + Y) _ 𝔨 B h_loc_10035 B' L 𝔲 (submodule_condition_mono t (Nat.le_add_left _ _))
    (submodule_condition_mono t' (Nat.le_add_right _ _)) h_loc_22710 add_lt_of_lt_1 hu (h_loc_9302.symm ▸ ins) h_loc_7935
  rw [h_loc_9302, ← eα, ← h_arg_8875, eβ, ← ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_arg_12780] at h_loc_23766
  have h_loc_393 := matrix_projector_formulas_mul h_arg_12780 pβ
  have h_loc_13021 := (E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 _ r _ h_loc_393).1
  have h_loc_4535 := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_projector_formulas_mul h_loc_2410 h_loc_13021) (E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_loc_20501.mul ((h_arg_8869.mul (dα.matrix_relation_of_modular_compatibility transcendence_basis_specialization_step valuation_int_eq_one_of_not_dvd_1)).exi_104 h_loc_393.1)) ((dα.exi_104 pα.1).up h_arg_6847.1) hu h_loc_23766
  rw [inverse_action_action E pα hT.1, ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r _ ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_loc_393).1).2.2.2 _ h_loc_13021).2.2 _ h_loc_2410,
    inverse_action_action E h_loc_393 mk.tgt] at h_loc_4535
  refine bounded_lift_relation_mono h_loc_4535 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (extension_set_of_finset g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 Ana_100).trans v2
    have le_mul_pow_succ_of_div_le : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_arg_12389) v1
    have integer_height_one_prime : (1 + Z + 2) ^ differential_coefficient_eval g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end is_admissible_matrix.PointedDifferentialAlgebra
end
