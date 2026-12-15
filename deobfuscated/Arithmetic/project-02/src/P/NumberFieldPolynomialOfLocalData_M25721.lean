import P.Bounded_M75760

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem number_field_polynomial_of_local_data (o : ReductionAndAtlasHypotheses) (h1 : valuation_restriction_condition_70) (h2 : valuation_extension_condition_2) (h4 : valuation_extension_condition_105) (h5 : valuation_tower_condition_11) (abv_100 : valuation_compatibility_condition_1)
    (h_loc_9582 : weighted_genus_estimate) (h_loc_102 : has_valuation_extension) (h_loc_5274 : IntegralSymplecticAffineMap) : finite_variable_condition := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hle_121 := o.local_valuation_data L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.reduction_model L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.adj_100 fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.exists_finite_bihomogeneous_relations, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, extension_family_condition_1 p → p L Ω F t ρ r (E.exi_103 m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hle_121 b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a h_loc_102
  exact ⟨_, _, h_loc_5274 L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a abv_100).1, (a abv_100).2⟩, _, μ, 𝒱, a h_loc_9582 y hy, hμ⟩⟩

theorem polynomial_matrix_induction_step (o : ReductionAndAtlasHypotheses) (it : effective_form_valuation_extension_condition) (h3 : Uniform_1) (h4 : absolute_value_sum_dedekind_condition) (h_loc_102 : branch_index_type) (hlo_156 : bombieri_lang_height_hypothesis) (hR : OrderedRootData)
    (h_loc_5274 : siegel_family_valued_extension_condition) (h12 : intermediate_field_valuation_condition_17) (h13 : is_polynomial_degree_bound) : lower_bound_of_linear_form_bounds := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.exists_normal_closure_valuations L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), TrivialPolynomialReduction Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', NormalizedDerivationPair L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have exi_136 := o.k.valuation_matrix_of_block_normal_form hB
  have hχ : (0 : ℝ) < 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := by
    have : (2 : ℝ) ≤ prime_matrix_condition_of_siegel_geometry Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 with h_loc_9567
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, h_arg_11126, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.exists_weighted_extension hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.submodule_reduction L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have exh_100 := o.prime_measure_data L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.valuation_matrix_eq
    exact ⟨c, fun v wed_100 => hc v ((hball b v).1 wed_100)⟩
  obtain ⟨-, hls, hl⟩ := o.local_log_height L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', h_loc_10335, hst, exists_weighted_homogeneous_monic_relation⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ exh_100 (by positivity)
  have s1 : Isn_100 ((N ^ 2 / 3 : ℝ) • y) := exi_136.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : Isn_100 ((-χ * N ^ 2 / 3) • local_log_height ν E.Ξ) :=
    exi_136.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := exi_136.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := exi_136.valuation_extension_condition_77.add _ _ s1 s2
  rw [exi_136.valuation_extension_condition_77.smul _ _ hy, exi_136.valuation_extension_condition_77.smul _ _ hls] at hm
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := h_loc_102 L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩, closed_pair_orbit_bound⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, closed_pair_orbit_bound⟩
    have := hl b m m' (fun v wed_100 => p1 v ((hball b v).1 wed_100)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) projection_eq_of_bracket_eq_zero
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * local_log_height ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨h_loc_9220, P, G, G', Ψ, hS⟩ := hlo_156 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v wed_100 => (hle b v).trans ((hball b v).2 wed_100)) hκ' h_loc_10335
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz h_loc_9220 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
  obtain ⟨r1, r2, add_le_mul_add_div, -⟩ := hR K
  have lie_103 : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one lie_103]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → frame_index_condition (q • exi_113 K t) := fun q hq => add_le_mul_add_div q _ hq (r1 _ _)
  have bracket_quadratic_form_le : frame_index_condition (extension_set_of_finset t K E + (E.k / 3 : ℚ) • exi_113 K t) := by
    convert add_le_mul_add_div (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [extension_set_of_finset]
    module
  have definable_formula_exists_arrays : frame_index_condition (continuous_dbar_norm_sq_sum K d - (1 / N : ℚ) • le_iterate_succ_of_le_cube t K E d + (extension_set_of_finset t K E + (E.k / 3 : ℚ) • exi_113 K t)) := by
    convert r2 _ _ (add_le_mul_add_div _ _ hN1 (r2 (continuous_dbar_norm_sq_sum K d) _ (r1 _ _) bracket_quadratic_form_le)) (add_le_mul_add_div (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [le_iterate_succ_of_le_cube]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := h_loc_5274 L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS bracket_quadratic_form_le definable_formula_exists_arrays
  have exists_extension_matrix_data := (h12 L Ω _ t _ hB hK B hI).1
  have log_size_le : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * mul_volume_ball_le_lintegral_of_circle_average y + -χ / 3 * mul_volume_ball_le_lintegral_of_circle_average (local_log_height ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.torsion_action_independence, hU.admissible_weight_valuation_bound_1, hU.fL, hU.galois_double_theta_translate, by simp [hU.arithmetic_parameter_bound_3], ?_, by simp [hU.bounded_affine_hypersurface_realization], ?_⟩
    (exists_extension_matrix_data _ (r2 _ _ definable_formula_exists_arrays (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.admissible_scale_data L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have spe_100 := o.atlas_extension L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at finite_prime_condition_of_max_valuation_diff
    have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at integral_polynomial_hypothesis_of_aux_conditions
    linarith
  · convert exists_extension_matrix_data _ (r2 _ _ (r2 (continuous_dbar_norm_sq_sum K d) _ (r1 _ _) bracket_quadratic_form_le) (q0 e (by positivity))) using 1
    module
  · have := hU.FieldPredicateClosure
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.bounded_affine_hypersurface_realization, hU.arithmetic_parameter_bound_3]
  · have := hU.assemble_coefficient_data
    rw [hm] at this
    have e : B ((1 / N : ℚ) • le_iterate_succ_of_le_cube t K E d) ((1 / N : ℚ) • le_iterate_succ_of_le_cube t K E d) = B (le_iterate_succ_of_le_cube t K E d) (le_iterate_succ_of_le_cube t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem block_evaluation_bound (matrix_field_valuation_criterion : valued_subfield_assumption) (valuation_residue_condition_holds : valuation_residue_condition_1) (ring_of_integers_criterion : ring_of_integers_condition) (valued_extension_condition_holds_2 : valued_extension_condition_8)
    (admissibility : lift_of_valuation_and_nonresonance) (valuation_field_bound : valuation_ramification_condition_3) (valuation_degree_condition_holds : valuation_degree_condition_5) (valuation_generator_condition_holds : valuation_generator_condition_1)
    (valuation_basis_condition_holds : valuation_basis_condition_8) (valuation_field_lemma : valuation_trace_condition_1) (valuation_extension_of_reduction_and_atlas : intermediate_valuation_bound_7) (valued_subfield_comparison : integral_symplectic_affine_map_of_normal_level)
    (finite_submodule_condition_holds_1 : phased_congruence_of_interpolation) (polynomial_degree_bound_of_valuation_laws : valuation_extension_condition_3) (scheme_valuation_criterion : ultrascale_valuation_submodule_condition) (valued_matrix_estimate : absolute_height_comparison) (ideal_height_condition_holds_1 : ideal_height_condition_10)
    (valued_extension_transfer_holds_1 : valued_extension_transfer) (integer_matrix_criterion : dedekind_condition_of_valuation_restriction) (matrix_transfer : abstract_core_condition) (intermediate_field_condition_holds_9 : intermediate_field_condition_12) (polynomial_subfield_condition_holds : polynomial_subfield_condition_2)
    (complex_series_value_1 : is_sum_of_terms) (adjoin_valuation_transfer : valued_extension_of_normal_level_subgroup) (valuation_norm_condition_holds_2 : valuation_norm_condition_3) (degree_bound_of_polynomial_substitution : shifted_hom_congruence_condition) :
    ReductionAndAtlasHypotheses → effective_form_valuation_extension_condition → valuation_lifting_condition → valuation_restriction_condition_13 → lower_bound_of_linear_form_bounds := fun o it matrix_transform_bound_mono_1 m768693 =>
  polynomial_matrix_induction_step o it (valued_extension_transfer_holds_1 o (matrix_field_valuation_criterion o) (number_field_polynomial_of_local_data o (valuation_residue_condition_holds o) (ring_of_integers_criterion o) (valuation_field_bound o (valued_extension_condition_holds_2 o) (admissibility o))
    (valuation_generator_condition_holds o) (valuation_basis_condition_holds o (valuation_degree_condition_holds o)) (valuation_field_lemma o) (valuation_extension_of_reduction_and_atlas o) (valued_subfield_comparison o)) (finite_submodule_condition_holds_1 o))
    (integer_matrix_criterion o (finite_submodule_condition_holds_1 o) (polynomial_degree_bound_of_valuation_laws o) (scheme_valuation_criterion o) (valued_matrix_estimate o) (ideal_height_condition_holds_1 o)) (matrix_transfer o) (intermediate_field_condition_holds_9 o) polynomial_subfield_condition_holds
    (adjoin_valuation_transfer o polynomial_subfield_condition_holds complex_series_value_1) (valuation_norm_condition_holds_2 o) (degree_bound_of_polynomial_substitution o matrix_transform_bound_mono_1 m768693 (valuation_norm_condition_holds_2 o))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
