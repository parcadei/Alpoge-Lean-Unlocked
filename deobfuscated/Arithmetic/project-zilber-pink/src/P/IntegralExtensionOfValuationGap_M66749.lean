import P.NumberFieldCoordinateConditions_M89191
import P.IsIntegralOfPrimeLocalTests_M52667

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix MvPolynomial
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open PolynomialMatrix_4.finite_family_element.K (ThetaLevelHypotheses)

open PolynomialMatrix_4.adjoint_lie_word_functional PolynomialMatrix_4.GroupActions PolynomialMatrix_4.finite_family_element.K in
theorem integral_extension_of_valuation_gap (f : ThetaLevelHypotheses) (lv : finite_scale_index.F.CanonicalHeights_1) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fr : dehomogenization_coeff_spec_1) (permuted_coordinate_valuation_gap : field_generation_condition_6) : IntegralExtensionTheory.algebraic_parameter_theta_condition := by
  intro D M κ _ θ 𝒯 M0 lie_word_functional_list B ζ b C norm_sub_real_le_one_add_im commuting_matrix_polynomial_relation exists_limit_polynomial_system hX hb hm Γ l g V hV
  classical
  have orbit_height := B.model
  have hno := (f.siegel_finiteness _ _ _ _ _ orbit_height).1
  have c := local_orbit_comparison lv reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration M0 hno (symplectic_comparison_of_auxiliary_bounds D M κ θ 𝒯 M0 lie_word_functional_list B) l g
  have e : Closed_1 D.L D.y₀ Γ = SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ) := funext fun W => propext (fr D Γ g W)
  have logarithmic_error_bound_1 : matrix_domain_condition D.L D.y₀ Γ = SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Γ) := by unfold matrix_domain_condition; rw [e]; rfl
  have eva_101 : domain_pair_condition D.L D.y₀ Γ = SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) := by
    unfold domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data; rw [logarithmic_error_bound_1]; rfl
  rw [e] at hV
  rw [eva_101]
  refine ⟨?_, fun δ d e K he hK hζ h_loc_11894 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := PolynomialMatrix_4.exists_derivative_of_vanishing hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : PolynomialMatrix_4.finite_family_element.bounded_degree_field_condition d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := exists_common_power_bound (M := 1) hb (by omega) hm
  have analytic_polynomial_condition_of_special_linear : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => scale_separation_estimates_1 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) analytic_polynomial_condition_of_special_linear he hK'.localized_indicator_weight_sub_eq
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul mem_subfield_of_algebraic_sequence mem_subfield_of_algebraic_sequence) (Nat.le_succ _)) (by omega) u4 h_loc_20248
  have hO := fun e (he : 0 < e) => permuted_coordinate_valuation_gap D M κ θ 𝒯 M0 lie_word_functional_list B b C (δ + 1) (8 * e * b) exists_limit_polynomial_system (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := hnum e he
  obtain ⟨d₁, -, -, blm_100, def_100, -⟩ := hnum 1 one_pos
  have h_loc_20465 := orbit_family_card_le f orbit_height commuting_matrix_polynomial_relation one_pos hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX (hO e he) a3 a1 le_one_sub_inv_mul
  have hfin : {W | SiegelGeometry.F.domain_pair_condition D.X (exists_valuation_comparison_family θ) (field_matrix_data D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := h_loc_20465 s fun W hW => h1 hW
    omega
  have hq := fun W' => subalgebra_orbit_invariance (W' := W') c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations (is_subalgebra_orbit_image := field_matrix_data D M) (h_arg_2979 := dyadic_derivation_condition D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := specialization_bounds_eq lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (closure_arithmetic_image (isi_100 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset l S) (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ orbit_height commuting_matrix_polynomial_relation).1 hV
  have hsub : {W | SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) V W} ⊆ _ '' {W | SiegelGeometry.F.domain_pair_condition D.X (exists_valuation_comparison_family θ) (field_matrix_data D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, constant_le_scale_pow he (iterate_two_pow_le_ack.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_loc_20465 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (complex_coordinate_condition D.n ℝ)), ∀ W, W ∈ s ↔ SiegelGeometry.F.domain_pair_condition D.X (exists_valuation_comparison_family θ) (field_matrix_data D M) V W ∧
        SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W = SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun j : Fin (SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 projection_eq_of_bracket_eq_zero using fun W hW => (exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation one_pos hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k shifted_commutator_sandwich_eq_zero mul_106 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ shifted_commutator_sandwich_eq_zero).trans (Nat.mul_le_mul_right _
        (h_loc_20465 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k mul_106⟩,
        PolynomialMatrix_4.local_approximation_bound.coeff_prod_mem_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (projection_eq_of_bracket_eq_zero W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, closed_subset_cone hW'.1.1, fun j => ⟨Q j, bracket_quadratic_form_le j, definable_formula_exists_arrays j, eva_104 j⟩, fun Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (homogeneous_relation_of_integral_extension f orbit_height h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [ValuationExtensionWithFrame, logarithmic_error_bound_1]
    refine ⟨⟨hW'.1, map_zeta_ratio_inv_action⟩, fun Y' ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ le => by_contra fun z => ?_⟩
    have := invariant_closed_set_comparison c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations hW'.1 mixed_anticommutator_eq_scaled_delta ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_ambient_component c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations mixed_anticommutator_eq_scaled_delta
    have d1 := interpolation_data_congr c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations ((c.cl W').1 hW'.1.1).2.le
    have exists_subst_hom_preserving_constant : Y ⊆ SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (local_approximation_bound.one_matrix_action τ).symm⟩
    have d2 := dim_saturation_eq c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations y
    rw [SiegelGeometry.F.dim, interpolation_data_congr c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations ((c.cl _).1 mixed_anticommutator_eq_scaled_delta.1).2.le] at d2
    obtain ⟨ω', unit_equation_ratio_height_le⟩ := determinant_product_equations_of_fintype Y (exists_subst_hom_preserving_constant.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (homogeneous_relation_of_integral_extension (w := SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) W') f orbit_height y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := unit_equation_ratio_height_le j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, abv_100⟩ := (exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation one_pos hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX (hO 1 one_pos) def_100 h1 rfl).2
    obtain ⟨-, PP, c, -, re, separating_coordinates_smul⟩ := exists_limit_polynomial_system
    refine ⟨_, subgroup_image_eq_orbit Γ _ ▸ h3 _ h4, differentiable_at_of_commutes_with_i lv lie_compatible_arithmetic_action l re (fun P h => (separating_coordinates_smul P h).1) abv_100 ?_⟩
    exact_mod_cast (scaled_square_le_power_bound analytic_polynomial_condition_of_special_linear hK'.localized_indicator_weight_sub_eq (Nat.succ_pos _) mem_subfield_of_algebraic_sequence (by omega) blm_100 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _))) _)

end PolynomialMethods.F
