import P.ExistsUniversalSupportPolynomial_M78183
import P.HomogeneousMemSpanOfDegreeGt_M47058
import P.PolynomialSumRangeBound_M96150
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology SiegelGeometry
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison)
open MvPolynomial (X aeval rename)

theorem derivation_const_root_of_unity {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := exists_congruent_lift_of_small_coordinates 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem double_pair_locus_pow_eq_one_1 {M : ℕ} (M0 : 0 < M) : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), galois_equivariant_correspondence_growth.dou_100, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem analytic_continuation_of_nondegeneracy (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (dq : weighted_degree_sequence_condition.valuation_extension_condition_22) (dot_product_singleton_words : matrix_translation_half_bound)
    (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1) (evr_100 : vector_submodule_of_matrix) (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (gc : conjugate_lift_and_filtered_expansion) (cl : intermediate_field_matrix_condition_8) : dedekind_arithmetic_condition_68 := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T h_loc_4391 δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators⟩ := hM M M0 hd
  have b := combine_algebra_blocks g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  have U := AnalyticFieldExtensions.exists_universal_support_polynomial exists_square_decomposition_of_quartic deriv_eq_sub_base_value tensor_valuation_bound dot_product_singleton_words ad_cube_apply_eq_ad_apply evr_100 b
  obtain ⟨𝔭, -, hp⟩ := (core_condition_22 g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, decode_assignment, E2⟩ := AnalyticFieldExtensions.alg_hom_eq_of_separable_pow dq (Y := theta_coordinate_value_pow_four_transform g r) (θ := is_admissible_matrix.co M) (ζ := galois_equivariant_correspondence_growth.dou_100 M)
    (O := fun x => uniform_polynomial_criterion 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1 g_of_lefschetz_and_symmetric_operators.exists_independent_descent σ (by
        rw [CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => galois_equivariant_correspondence_growth.dou_100 M : ℕ → ℂ) = 0 := derivation_const_root_of_unity δ (double_pair_locus_pow_eq_one_1 M0)
  have exists_bounded_span_witness : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, is_admissible_matrix.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), is_admissible_matrix.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => is_admissible_matrix.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, exists_bounded_span_witness, eventually_exists_constrained_approximation (δ := δ) c0 (fun m (o : Option (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M)) => o.elim (galois_equivariant_correspondence_growth.dou_100 M) (definable_coordinate_bounds (is_admissible_matrix.co M (T m))))
    (fun m o => o.elim 0 (h_loc_4391 m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩
  have h_loc_15320 : sym (scalar_tower_polynomial_comparison (T m)) = T m := CompatibleRealComplexCoordinates.sym_of_symmetric (hT m).1
  have v0 : scalar_tower_polynomial_comparison (T m) ∈ {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} := show sym _ ∈ theta_coordinate_value_pow_four_transform g r by rw [h_loc_15320]; exact hT m
  let y : ℂ → is_admissible_complex_matrix g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have mixed_anticommutator_eq_scaled_delta : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have frame_residual : ∀ k, y 0 k = is_admissible_matrix.co M (T m) k / is_admissible_matrix.co M (T m) (none, c₀) := fun k => congrFun deformed_anticommutator _
  have on : AnalyticFieldExtensions.power_series_evaluation_condition {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} (fun v => is_admissible_matrix.co M (sym v)) (none, c₀) (scalar_tower_polynomial_comparison (T m)) (y 0) :=
    ⟨v0, by simpa only [h_loc_15320] using n0, funext fun k => by simp only [F.exists_intermediate_field_with_indep_generators, h_loc_15320, frame_residual]⟩
  obtain ⟨ψ, psi_middle_block, psi_right_coordinate, valuation_append_apply⟩ := U.lift ci h_le_2310 on
  have psi_cast_add : ψ (y 0) = scalar_tower_polynomial_comparison (T m) := on.2.2 ▸ psi_right_coordinate.self_of_nhds
  have ne : ∀ k, is_admissible_matrix.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((frame_residual k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, uniform_polynomial_criterion 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have exists_polynomial_relations_of_integral : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => differential_criterion_of_chordal_bounds _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← decode_assignment _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have affine_lie_morphism_of_torsion_fixed : ∀ᶠ s in 𝓝 0, AnalyticFieldExtensions.power_series_evaluation_condition {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} (fun v => is_admissible_matrix.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, exists_polynomial_relations_of_integral, delta_le_initial_mul_pow_two, mixed_anticommutator_eq_scaled_delta.continuousAt.eventually valuation_append_apply] with s s1 s2 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos
    obtain ⟨τ, t1, t2, matrix_submodule_bound_combined⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(mul_vec_eq_zero_of_det_ne_zero none rfl).symm, rfl]) s1
    have := CompatibleRealComplexCoordinates.sym_of_symmetric t1.1
    exact determinant_product_equations_of_pos ⟨scalar_tower_polynomial_comparison τ, show sym _ ∈ theta_coordinate_value_pow_four_transform g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.exists_intermediate_field_with_indep_generators, this] using congrFun matrix_submodule_bound_combined k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (psi_middle_block.comp mixed_anticommutator_eq_scaled_delta).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => scalar_tower_polynomial_comparison (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (scalar_tower_polynomial_comparison (T m))
  have sl : ∀ s : ℂ, sym (scalar_tower_polynomial_comparison (T m) + s • w) = T m + s • sym w := fun s =>
    ((CompatibleRealComplexCoordinates.invariant_form_coordinates_1 _).map_add _ _).trans (congrArg₂ (· + ·) h_loc_15320 ((CompatibleRealComplexCoordinates.invariant_form_coordinates_1 _).map_smul _ _))
  have coeff_add_2 := analyticAt_pi_iff.1 (U.ana_103 _ v0)
  have main : ∀ j : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M, is_admissible_matrix.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => definable_coordinate_bounds (is_admissible_matrix.co M (T m + s • sym w)) j) (h_loc_4391 m j) 0 := fun j hj => by
    have a1 := ((coeff_add_2 j.1).fun_div (coeff_add_2 j.2) (by simpa only [h_loc_15320] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw psi_cast_add.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have le_one_sub_inv_mul : HasDerivAt (fun s => x s (some j)) (h_loc_4391 m j) 0 := hasDerivAt_pi.1 cubic_parameter_bound (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique le_one_sub_inv_mul]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [affine_lie_morphism_of_torsion_fixed, ne _ hj, differential_criterion_of_chordal_bounds (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, definable_coordinate_bounds]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 mul_vec_eq_zero_of_det_ne_zero
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at mul_vec_eq_zero_of_det_ne_zero
    show _ = is_admissible_matrix.co M (sym (ψ (y s))) j.1 / is_admissible_matrix.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 mul_vec_eq_zero_of_det_ne_zero
  refine ⟨sym w, sym_apply_comm w, ?_, main⟩
  have d0 := (coeff_add_2 (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => is_admissible_matrix.co M (sym v) (none, c₀)) (scalar_tower_polynomial_comparison (T m)) w = D at d0
  refine g_of_lefschetz_and_symmetric_operators.base.scalar_eq_zero_of_tangent_relation (local_component_lifting (T m)) (hT m).2 _ (D / is_admissible_matrix.co M (T m) (none, c₀)) ((sym_apply_comm w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((evr_100 g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have mul_vec_eq_zero_of_det_ne_zero : T m + s • sym w ∈ theta_coordinate_value_pow_four_transform g r := sl s ▸ s1
  rw [definable_coordinate_bounds, div_mul_cancel₀ _ s2, (((evr_100 g r).1 _ mul_vec_eq_zero_of_det_ne_zero).2.2.2 M (none, i)).2]
  rfl

end is_admissible_matrix.galois_equivariant_correspondence_growth
