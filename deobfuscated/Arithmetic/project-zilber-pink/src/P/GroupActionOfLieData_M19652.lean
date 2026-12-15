import P.ExistsCommonCoordinateIndexing_M22998
set_option autoImplicit false
namespace differential_continuity_condition.ControlledDifferentialFactorization
open Matrix Set differential_continuity_condition.OrthogonalCoordinateConditions differential_continuity_condition.intermediate_field_matrix_condition_8 differential_continuity_condition.is_regular_within_at
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie exists_uniform_specialization_bounds exi_130 trace_span_of_paired_scalars dyadic_quadratic_valuation_bound subobject_of_weighted_submodule mem_of_iterate_smul_relation level_function_space)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem countable_lie_1 (g : ℕ) : Countable (Lie g) := by
  have : Countable (upper_half_plane_relation g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (upper_half_plane_relation g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (upper_half_plane_relation g ℚ) => Submodule.span ℚ (s : Set (upper_half_plane_relation g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem group_action_of_lie_data (o : Top.ThetaLevelHypotheses) (hF : SiegelGeometry.zilber_pink_height_bound_1) (H : matrix_norm_bound_1.IrreducibleChartCriterion) (mod : SiegelGeometry.uniform_valuative_condition) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (del : quantitative_matrix_descent_criterion) (cl : intermediate_field_matrix_condition_8) (dom : local_conjugate_weight_compatibility)
    (main : Quantitative_1) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) (j : G → WittCoordinateLift g → ℂ) (w : ℕ)
    (d : ApproximateRootTranslations 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : SiegelGeometry.F.NoetherianHeightHypotheses (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) ∧
    ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, SmallParameterValuation (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) (dyadic_derivation_condition 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (dyadic_quadratic_valuation_bound 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).eve_100 (Top.exists_normal_closure_valuations o.l1 o.exists_square_decomposition_of_quartic del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := exists_independent_subfamily_span_eq st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨bounded_polynomial_projection, adjoin_image_eq_top_of_base_change⟩ := exists_prime_le_of_derivative_det_not_mem (D := exists_uniform_specialization_bounds 𝔥) (S := mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)) (𝓕' := filtered_piece_le_homogeneous_image 𝔥 a j w ⊤) o.n1 hN
    (projective_image_of_tuple_closure p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, one_matrix_action.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, is_regular_within_at.inverse_arithmetic_action _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    mem_closure_empty_iff_algebraic specialization_bound_union fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := exists_ring_model_of_galois_rat_func d P.exists_spanning_field_generators P.fin
  have n := c.algebra_tower_comparison bounded_polynomial_projection (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := countable_lie_1 g
  have mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.F.zilber_pink_height_bound_2 (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ₀) (dyadic_derivation_condition 𝔥 a Λ₀) := exists_local_analytic_factorization (c.gen o.n1 n adjoin_image_eq_top_of_base_change)
    ((countable_range fun 𝔨 : Lie g => exists_nsmul_mem_lattice_span a Λ₀ (exists_uniform_specialization_bounds 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, shifted_commutator_sandwich_eq_zero, ⟨x, mul_106⟩, rfl⟩
      obtain ⟨h_loc_10035, evr_100, blm_100⟩ := (o.polynomial_matrix_data_5 g x).1 𝔨 mul_106
      obtain ⟨def_100, par_102, -⟩ := (o.polynomial_matrix_data_5 g x).2.1 h_loc_10035 evr_100
      have auxiliary_height_bound := Top.bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero
      rw [← blm_100, par_102] at auxiliary_height_bound ⊢
      exact exists_nonzero_specialization_factor hF H st P def_100 auxiliary_height_bound) fun p u => by
      obtain ⟨m1, dot_product_singleton_words⟩ := (o.exists_affine_fourth_power_repr g).2.2.2.2 p u.1
      have ad_cube_apply_eq_ad_apply : ∀ 𝔨 : Lie g, p ∈ exists_uniform_specialization_bounds 𝔨 → subobject_of_weighted_submodule p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        dot_product_singleton_words 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have number_field_polynomial_data_2 := (((o.polynomial_matrix_data_5 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨exists_nsmul_mem_lattice_span a Λ₀ (exists_uniform_specialization_bounds (subobject_of_weighted_submodule p)), ⟨⟨_, ad_cube_apply_eq_ad_apply 𝔥 u, ⟨p, number_field_polynomial_data_2⟩, rfl⟩, 1, one_mem _, p, number_field_polynomial_data_2, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, shifted_commutator_sandwich_eq_zero, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨h_loc_10035, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 shifted_commutator_sandwich_eq_zero
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.bounded_arithmetic_theta_mono_congr_1 (ad_cube_apply_eq_ad_apply h_loc_10035 (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (matrix_map_action_mul_1 d _ _ (Top.bounded_arithmetic_theta_mono_congr_1 shifted_commutator_sandwich_eq_zero t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => dyadic_condition_image d dom P.exists_spanning_field_generators h γ) (orbit_image_of_sequence_subset d le_top) mul_vec_eq_zero_of_det_ne_zero (zp τ₀ t₀).2.1
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := o.q _ G a Λ (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ₀) (filtered_piece_le_homogeneous_image 𝔥 a j w Λ) _ (dyadic_derivation_condition 𝔥 a Λ) n
    (invariant_uniform_domain d Λ) (fun W h => ⟨(c.definable_of_prime_presentations W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (exists_stable_lattice_span d P.exists_spanning_field_generators P.fin le) (fun S h γ _ => dyadic_condition_image d dom P.exists_spanning_field_generators h γ) (orbit_image_of_sequence_subset d le) mul_vec_eq_zero_of_det_ne_zero
  have hu : ∀ W, exists_bounded_galois_extension (fun p q => ∃ γ ∈ Λ, q = a γ p) W = exists_nsmul_mem_lattice_span a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨bracket_quadratic_form_le, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((exists_stable_lattice_span d P.exists_spanning_field_generators P.fin le W).1 h).2, definable_exists_finite_coefficient_data.1, ?_, definable_exists_finite_coefficient_data.2⟩,
    normal_level_polynomial_bound op, o.power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data (normal_level_polynomial_bound op)⟩⟩
  · obtain ⟨evr_100, blm_100, -⟩ := (o.polynomial_matrix_data_5 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← saturation_le_prime d le s, ← blm_100]
    exact definable_formula_exists_arrays _ (exists_nonzero_specialization_factor hF H st P evr_100 (blm_100.le.trans s))
  · rw [show exists_convex_interpolation_data _ _ _ = _ from eva_104.trans
      (interpolation_data_congr c.cl o.n1 n c.act c.definable_of_prime_presentations (orbit_subset_of_invariant c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end differential_continuity_condition.ControlledDifferentialFactorization
