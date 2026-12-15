import P.CompatibleLevelOperators_M12611
import P.ExistsNormalizedGenericPoint_M10764
import P.ExistsMapOfProjectiveRelations_M75138
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsDerivativeOfVanishing_M81738
import P.MatrixActionMemOfMapsLe_M88026
import P.CoordinateDerivativeOfSimpleRoot_M90482

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix MvPolynomial
open SiegelGeometry.F (exists_valuation_comparison_family)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open PolynomialMatrix_4.finite_family_element.K (ThetaLevelHypotheses)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data SeparatingFormFamily)
variable {D : IsHypersurfacePresentation} {M : ℕ} {Γ : Subgroup (matrix_transformation_group D.n)}

theorem homogeneous_relation_of_integral_extension (f : ThetaLevelHypotheses) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯) (h : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (PolynomialMatrix_4.GroupActions.closed_subset_cone h.1 hτ))
  rw [(f.siegel_finiteness A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.complex_norm_data κ _ (((f.siegel_field A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← PolynomialMatrix_4.local_approximation_bound.eval_binary_form_smul p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem isi_100 (lv : finite_scale_index.F.CanonicalHeights_1) : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ s ∈ D.norm_kronecker_eq_mul M, γ * s * γ⁻¹ ∈ D.norm_kronecker_eq_mul M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨algebraic_adjoin_of_dimension_gap lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem local_orbit_comparison (lv : finite_scale_index.F.CanonicalHeights_1) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (M0 : 0 < M) {𝓕} (n : SiegelGeometry.F.NoetherianHeightHypotheses D.X 𝓕)
    (cl : ∀ W, SiegelGeometry.F.Closed_1 D.X 𝓕 W ↔ SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) W = W) (l : D.norm_kronecker_eq_mul M ≤ Γ) (a : Γ ≤ D.norm_kronecker_eq_mul 1) :
    SeparatingFormFamily (fun γ : Γ => arithmeticAction_1 γ.1) ((D.norm_kronecker_eq_mul M).subgroupOf Γ) D.X 𝓕 (finite_closure_of_mul_sub_mul D Γ) :=
  ⟨fun x u => ⟨local_approximation_bound.one_matrix_action x, fun γ _ => ⟨matrix_action_mem_of_maps_le lv (a γ.2) u, fun _ _ => local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ x⟩⟩,
    ⟨fun z => ((reindex_sigma_of_admissible D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := saturation_of_divisor_data.1 ((cl W).1 h).1
      refine (cl _).2 ⟨saturation_of_divisor_data.2 ⟨Set.forall_mem_image.2 fun x u => matrix_action_mem_of_maps_le lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (closure_arithmetic_image (isi_100 lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, evr_100, blm_100, def_100⟩ := h2 _ (matrix_action_mem_of_maps_le lv (a γ⁻¹.2) u) fun v => n ⟨_, v, inverse_action_action γ.1⁻¹ x⟩
      exact ⟨_, dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv (a γ⁻¹.2)) evr_100, blm_100, Set.forall_mem_image.2 fun y v =>
        (congrArg f (inverse_action_action γ.1 y)).trans (def_100 y v)⟩,
    fun W h s u => saturation_eq_self_iff.1 ((cl W).1 h).2 s.1 u, fun W => ((zero_free_polydisc_iff_ring_bifiltration D Γ a).2.1 W).trans (by
      rw [subgroup_image_eq_orbit]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (saturation_eq_self_iff.2 fun γ u => saturation_eq_self_iff.1 e γ (l u)))).symm)⟩
theorem differentiable_at_of_commutes_with_i (lv : finite_scale_index.F.CanonicalHeights_1) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (l : D.norm_kronecker_eq_mul M ≤ Γ) {PP c} {b ω : ℝ} (re : finite_transformation_bound D M PP c) (separating_coordinates_smul : ∀ P ∈ PP, matrix_transform_bounds D P c b)
    {S N} (h : coordinate_set_bound_2 D M S N) (o : b * N ^ 2 ≤ ω) : subgroup_growth_condition_1 D.L D.y₀ Γ ω (mem_of_iterate_smul_relation Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (algebraic_adjoin_of_dimension_gap lv g) (local_approximation_bound.lie_compatible_of_small_range a)
  obtain ⟨v, v1, v2⟩ := separating_coordinates_smul P hP _ _ N r n (local_approximation_bound.matrix_condition_map (algebraic_adjoin_of_dimension_gap lv g) d)
  rw [← (small_range_sequence_spec ⟨n.1, n.2.1, local_approximation_bound.mem_residue_set_map a.2.2⟩).2] at e
  generalize U.map (inv_height_bound_iff_mul_mem γ).mulVecLin = U' at n e v2
  have s : ∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1 : complex_coordinate_condition D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]
  have : Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (local_approximation_bound.eq_zero_of_residue_pairings n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (relation_closure_subset l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (mem_of_iterate_smul_relation Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ _).symm⟩
open IntermediateField in
theorem exists_number_field_containing_algebraic {d : ℕ} {K : IntermediateField ℚ ℂ} (h : complex_intermediate_field_bound d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', complex_intermediate_field_bound d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem singular_etale_chart_rename {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : CommonFormallyEtaleHypersurfaceChart K δ P) (c : ι → κ) : CommonFormallyEtaleHypersurfaceChart K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open PolynomialMatrix_4.adjoint_lie_word_functional PolynomialMatrix_4.GroupActions PolynomialMatrix_4.finite_family_element.K in
theorem valuation_comparison_of_linear_forms (f : ThetaLevelHypotheses) (lv : finite_scale_index.F.CanonicalHeights_1) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (fr : dehomogenization_coeff_spec_1) (permuted_coordinate_valuation_gap : field_generation_condition_6) : projective_image_growth_condition_1 := by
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
    obtain ⟨d', K', k', z, le⟩ := exists_number_field_containing_algebraic k norm_sub_real_le_one_add_im
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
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
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => singular_etale_chart_rename (definable_formula_exists_arrays j) j, rfl⟩, ?_⟩
    rw [ValuationExtensionWithFrame, logarithmic_error_bound_1]
    refine ⟨⟨hW'.1, fun τ h => ⟨closed_subset_cone hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (eva_104 j τ h)⟩⟩,
      fun Y' ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ le => by_contra fun z => ?_⟩
    have := invariant_closed_set_comparison c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations hW'.1 mixed_anticommutator_eq_scaled_delta ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_ambient_component c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations mixed_anticommutator_eq_scaled_delta
    have d1 := interpolation_data_congr c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations ((c.cl W').1 hW'.1.1).2.le
    have exists_subst_hom_preserving_constant : Y ⊆ SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (local_approximation_bound.one_matrix_action τ).symm⟩
    have d2 := dim_saturation_eq c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations y
    rw [SiegelGeometry.F.dim, interpolation_data_congr c.cl f.symplectic_shift hno c.act c.definable_of_prime_presentations ((c.cl _).1 mixed_anticommutator_eq_scaled_delta.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (homogeneous_relation_of_integral_extension (w := SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) W') f orbit_height y fun j => let ⟨k, _, h⟩ := (definable_formula_exists_arrays j).1; ⟨_, k, bracket_quadratic_form_le j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (exists_subst_hom_preserving_constant h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, abv_100⟩ := (exists_nonzero_vanishing_chart_polynomial f orbit_height commuting_matrix_polynomial_relation one_pos hζ hK' h_loc_11894 analytic_polynomial_condition_of_special_linear hX (hO 1 one_pos) def_100 h1 rfl).2
    obtain ⟨-, PP, c, -, re, separating_coordinates_smul⟩ := exists_limit_polynomial_system
    refine ⟨_, subgroup_image_eq_orbit Γ _ ▸ h3 _ h4, differentiable_at_of_commutes_with_i lv lie_compatible_arithmetic_action l re (fun P h => (separating_coordinates_smul P h).1) abv_100 ?_⟩
    exact_mod_cast (scaled_square_le_power_bound analytic_polynomial_condition_of_special_linear hK'.localized_indicator_weight_sub_eq (Nat.succ_pos _) mem_subfield_of_algebraic_sequence (by omega) blm_100 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (omega_le_degree_mul_pow h_loc_7277 (Nat.succ_pos _))) _)

theorem derivation_integrality_change_bound {κ : Type} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {ζ C C'} (t : CompatibleLevelOperators D θ θ' ζ a)
    (h : complex_matrix_bound_1 D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : derivation_scalar_integrality D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨group_action_of_lie_data, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨group_action_of_lie_data, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 map_zeta_ratio_inv_action
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, determinant_product_equations_of_fintype⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem valuation_descent_of_reduction (fr : projective_image_growth_condition_1) (re : intermediate_field_matrix_condition_19) (separating_coordinates_smul : unlikely_intersection_height_bound) (sp : field_matrix_condition) (complex_of_rooted_direction_system : eventual_theta_arithmetic_bound) (cn : intermediate_field_condition_7) (dyadic_quadratic_valuation_bound : exists_compatible_level_operators) {S : DerivationEmbeddingInvariance} (h : theta_relations_field_condition S) :
    Uniform_1 := fun n L J M _ m _ M0 lie_word_functional_list _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 lie_word_functional_list
  have s₀ := sp S D M M0 lie_word_functional_list _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', local_congruence_of_intertwining, t⟩ := dyadic_quadratic_valuation_bound D M _ _ _ M0 lie_word_functional_list B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l separating_coordinates_smul using fun P => separating_coordinates_smul D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 lie_word_functional_list B P c c0
  obtain ⟨b₀, complex_of_rooted_direction_system⟩ := complex_of_rooted_direction_system S h D M M0 lie_word_functional_list
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, local_congruence_of_intertwining, derivation_integrality_change_bound t (fr D M _ _ _ M0 lie_word_functional_list B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 lie_word_functional_list ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (separating_coordinates_smul P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (complex_of_rooted_direction_system b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := local_congruence_of_intertwining.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end PolynomialMethods.F
