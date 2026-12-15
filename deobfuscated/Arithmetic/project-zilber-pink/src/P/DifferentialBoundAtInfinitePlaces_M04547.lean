import P.EventuallyAndOfFieldExtensions_M02356
import P.ObservableFiltrationHypotheses_M23450

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

def analytic_place_condition (infinite_place_bounds_1 : ℕ) : Prop := ∀ g, arithmetic_index_condition infinite_place_bounds_1 g fun M => ∀ r (c₀ : is_admissible_complex_matrix g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (HomogeneousConePresentation g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ commutator_eq_pairing_smul g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end is_admissible_matrix.holds_for_admissible_forms
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem differential_bound_at_infinite_places {infinite_place_bounds_1 : ℕ} :
    arithmetic_level_condition infinite_place_bounds_1 → is_admissible_matrix.vector_submodule_of_matrix → admissible_weight → analytic_independence_condition_2 → coordinate_lift_compatibility → siegel_domain_cover_and_ideal_condition → analytic_family_condition_8 → lifted_coordinate_det_and_transformation → analytic_differentiability_hypothesis_1 → invariant_form_derivative_condition → analytic_growth_condition_19 → analytic_derivative_condition_77 → analytic_place_condition infinite_place_bounds_1 := by
  intro good _ combine_algebra_blocks analytic_independence_3 homogeneous_relation_matrix lattice_span_locus_mono h_arg_620 h_arg_742 transport_cartan_weight h_arg_8644 analytic_family_condition_holds analytic_coordinates_of_injective_deriv g
  classical
  have h_loc_9611 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_loc_9611 M hM hd
  obtain ⟨c', h_arg_14064, hG'⟩ := h_loc_9611 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_ne_209 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.field_tower_polynomial_criterion.2.1
  let up : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have height_linear_forms_le : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, co_mul_vec_eq_map_of_real_mul_vec, hpure⟩ := homogeneous_relation_matrix g r
  let Ok : Finset (is_admissible_complex_matrix g r (M * M)) × (right_index_finset (g + r) → is_admissible_complex_matrix g r M) × FiniteRelationWitnesses g M × (Fin g → FiniteRelationWitnesses g M) × (Fin r → FiniteRelationWitnesses g M) →
      invariant_forms_submodule (g + r) → Prop := fun i v => (ContainsSpecialLinear_1 h_arg_14064 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co (M * M)) i.1 ∧ (AffineLieDomainMap M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : HomogeneousConePresentation g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_loc_15676, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_le_7921, hU, int_109⟩ := (lattice_span_locus_mono g r _ c' h_arg_14064 hG').2 𝒰 h_loc_15676 _ hc₀
    obtain ⟨𝓜, orbit_height, hinv, h_loc_3113, hM'⟩ := h_arg_620 g r _ c' h_arg_14064 hG' 𝒰 h_loc_15676 _ hc₀ U h_le_7921 hU
    obtain ⟨hΓ, h_mem_2487, hx⟩ := h_le_7921
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co (M * M)) 𝒰 := fun v => by rw [h_mem_2487]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [coe_div_eq_coeff_div, Option.elim, F.exists_intermediate_field_with_indep_generators, height_linear_forms_le]
    have eva_108 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v wed_100 j hj =>
      height_linear_forms_le _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 wed_100).2 _ hj
    have h_ne_zero_1249 : ∀ v ∈ U.Ω, number_field_evaluation_estimate M (local_component_lifting (sym v)) θ ≠ 0 := fun v wed_100 => coeff_none_eq_eval M _ θ ▸ eva_108 v wed_100 _ hθ
    obtain ⟨P, hP⟩ := int_109 ⟨v1, (hO _).2 hv1.1⟩
    have h_loc_189 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_loc_9351 := hinv _ hθ
    simp only [height_linear_forms_le] at h_loc_9351
    obtain ⟨h_loc_11455, -, n, hn, hw⟩ := transport_cartan_weight g r M _ c' h_arg_14064 hG' hM h_ne_209 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_loc_8760, prime_bound_le, hC⟩ := h_arg_8644 _ _ U _ 𝓜 h_loc_189 (AffineLieDomainMap M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := orbit_height _ ((hH _).1 (hpure _ ((analytic_independence_3 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : invariant_forms_submodule (g + r), sym (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) = local_component_lifting (sym v) := fun v =>
              sym_of_symmetric (by rw [local_component_lifting, transpose_submatrix, symmetrization_symmetric])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [AffineLieDomainMap, of_apply, Fin.addCases_left, ← coeff_none_eq_eval, div_eq_mul_inv (lifted_complex_coordinate _ _ _)]
            exact 𝓜.mul_mem h1 h_loc_9351
          · simp only [AffineLieDomainMap, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact constant_mem_function_space _
        · simp only [AffineLieDomainMap, of_apply, Fin.addCases_right]
          exact h_loc_189.aev_100 _ (𝓜.mul_mem (orbit_height _ ((hH _).1 (co_mul_vec_eq_map_of_real_mul_vec M _))) h_loc_9351) _)
      (𝓜.pow_mem h_loc_9351 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_loc_11455 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v wed_100 => ⟨hl v (hU.mem v wed_100) (h_ne_zero_1249 v wed_100), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v wed_100)
        have abv_100 := U.valuation_compatibility_holds_2 γ hγ v wed_100
        have h7 := h_ne_zero_1249 v wed_100
        simp only [coeff_none_eq_eval]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_loc_2816 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, prime_bound_le v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (eva_108 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_loc_2816 v1 ⟨⟨h_loc_15676, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_arg_5067, h_loc_18551, h_le_7729, h_loc_17455⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_14860, differential_control_of_integrality⟩ := analytic_family_condition_holds _ _ U v1 C δ (h_loc_189.ana_103 δ hδ) h_loc_18551
      (hCf ▸ (h_loc_189.alg δ hδ h_loc_8760).mono C.sub) fun γ hγ v wed_100 => ⟨h_loc_8760 γ hγ v (C.sub wed_100), (h_loc_17455 γ hγ).1 v wed_100⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_loc_14860 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_loc_18551]; exact (h_loc_3113 δ hδ).2
    have szp_100 : C'.W = U'.Ω := spe_100.trans e2.symm
    obtain ⟨P', hP'⟩ := analytic_coordinates_of_injective_deriv _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.exists_chart_for_parameter_fiber v1 C'.mem⟩ (szp_100 ▸ C'.exists_polynomial_relation_of_etale)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.admissible_on_group, fun v wed_100 => hU.mem v (hsub wed_100), ?_,
      fun v wed_100 v' hv' h => e1 ▸ hU.sep v (hsub wed_100) v' (hsub hv') (funext fun j => by rw [← h_loc_14860, ← h_loc_14860, h]), hcon⟩,
      ⟨⟨szp_100, finite_prime_condition_of_max_valuation_diff.trans h_arg_5067⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (differential_control_of_integrality a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v wed_100 => ⟨eva_108 v (hsub wed_100) _ hc₀, fun j => (h_loc_14860 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [eval_zero_combination_eq_sq, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.scaled_span_pow_mul_mem
      refine ⟨|K|, fun v wed_100 i j => (hK v (hsub wed_100) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact (h_loc_17455 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v wed_100 => h.2 v (hsub wed_100)⟩
    · rw [integral_polynomial_hypothesis_of_aux_conditions]
      exact (h_loc_3113 _ (h_le_7729 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_loc_18551]
      exact h_loc_2816 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v wed_100 h0 => ?_⟩
  obtain ⟨𝒰, h_loc_15676, h𝒰⟩ := exists_support_system ((combine_algebra_blocks g r _ c' h_arg_14064 hG').off _ wed_100)
  obtain ⟨f, hf⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).1 c₀ v wed_100 h0
  choose k hk using ((combine_algebra_blocks g r M c 𝒯 hG).off _ wed_100).2
  have h2 : sym (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) = local_component_lifting (sym v) := sym_of_symmetric wed_100.2.1
  obtain ⟨y, hy⟩ := (h_arg_742 g M hM h_ne_209).1 (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) (by show sym _ ∈ exi_130 g; rw [h2]; exact wed_100.2)
  rw [h2] at hy
  have h_loc_2816 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_loc_15676, (h𝒰 _).2 (by rwa [height_linear_forms_le]), (h𝒰 _).2 (by rw [height_linear_forms_le]; exact hk none)⟩,
      ⟨wed_100, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (transport_cartan_weight g r M _ c' h_arg_14064 hG' hM h_ne_209 (by rw [sq]) _ y _).2.1 v wed_100 (coeff_none_eq_eval M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_loc_2816⟩, rfl⟩, hX _ v h_loc_2816⟩

end is_admissible_matrix.holds_for_admissible_forms
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem metric_bound_of_polynomial_height {infinite_place_bounds_1 : ℕ} :
    exists_symplectic_action_with_shift → exists_local_siegel_curve_relations → local_period_chart_of_vacuum_relations → analytic_section_of_local_period_chart → analytic_growth_condition_3 → local_section_continuity_condition → SiegelGeometry.holds_for_admissible_forms.vector_submodule_of_matrix → restricted_power_series_error_bound → analytic_polynomial_hypothesis_7 → annihilator_analytic_extension_condition → analytic_continuity_condition_56 → analytic_place_condition infinite_place_bounds_1 → number_field_polynomial_height_condition_6 → number_field_place_bound infinite_place_bounds_1 := by
  intro n1 mixed_sum_le_cube analytic_condition_6 continuity_condition_11 analytic_map_continuity_1 continuity_condition_9 evr_100 continuity_condition_5 finite_family_condition_32 h_arg_5111 germ atlas fin g
  classical
  have h_loc_9611 := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨integral_of_derivation_valuation_bounds, hs⟩ ⟨t1, mem_base_of_mem_dvr_localizations, eva_108⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_loc_9611 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (scalar_tower_polynomial_comparison (T t)) = T t := fun t ht => sym_of_symmetric (hs t ht).1
  set α : ℂ → invariant_forms_submodule (g + r) := fun t => scalar_tower_polynomial_comparison (T t) with hα
  have h_loc_6512 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ theta_coordinate_value_pow_four_transform g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (integral_of_derivation_valuation_bounds p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_loc_6512 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : LocalSiegelChart Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : Full_1 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.inertia_action_of_finite_order, Y.full.scalar_tower_polynomial_comparison⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := mixed_sum_le_cube _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h mem_base_of_mem_dvr_localizations
    exact eva_108 (by rw [← hsym _ mem_base_of_mem_dvr_localizations, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := analytic_condition_6 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := continuity_condition_11 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, dif_105, bounded_field_representation_one, h_arg_4291, h_loc_9241⟩ := continuity_condition_9 _ _ s t Y.U _ C α ρ a X
  have abv_100 := analytic_map_continuity_1 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, hsum, h_linIndep_16, hmem⟩ := evr_100 _ _ X.c a X.Δ X.D X.analytic_at_orbit_coordinates hcan dif_105 bounded_field_representation_one h_arg_4291
  have hw0 : a mem_subfield_of_algebraic_sequence ∈ X.D := X.analytic_at_orbit_coordinates.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), w ∈ X.D := X.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, u ∈ X.Δ := X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu2
  have hG : C.G = C.extended_automorphy_subgroup := funext fun v => by simp [LocalSiegelChart.G, hF.all.2]
  have hc : (fun w => 1 * X.exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrix_analytic_on ℂ X.exists_congruent_lift_of_small_coordinates {a mem_subfield_of_algebraic_sequence} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.cyclic_subspace_estimate i j _ hw0
  have wed_100 : ∀ i : t, ev (sym (α mem_subfield_of_algebraic_sequence)) (exists_integral_adjoint_separator X.c (.inr i) (a mem_subfield_of_algebraic_sequence)) = 0 := fun i => by
    have hz := (abv_100 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_loc_9241 _ hw0 _ hz.2, ← (X.val mem_subfield_of_algebraic_sequence hu2).1]
    exact continuity_condition_5 _ _ X.exists_congruent_lift_of_small_coordinates X.σ _ _ hg0 (X.analytic_sigma _ hw0) (hD.mono fun w hw => (abv_100 w hw).2.1) (X.eventually_forall_mem_valuation_ring _ hw0).2.1 hz.1
  obtain ⟨E, hE, exi_115⟩ := finite_family_condition_32 _ s t (sym (α mem_subfield_of_algebraic_sequence)) (fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence))
    (fun i => deriv (fun t => a t i) mem_subfield_of_algebraic_sequence) wed_100 hsum (X.eventually_analytic_orbit_relation mem_subfield_of_algebraic_sequence hu2)
  have hdn : LieGeneratingWeights X.c (a mem_subfield_of_algebraic_sequence) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ exists_det_difference_representation
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have global_bound_of_local_estimates := (X.analytic_at_orbit_coordinates.ana_103 mem_subfield_of_algebraic_sequence hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, global_bound_of_local_estimates.eventually exists_det_difference_representation, global_bound_of_local_estimates.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_36
      have hau := (X.analytic_at_orbit_coordinates.ana_103 u hu).differentiableAt
      refine ⟨h_integrable_36.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_integrable_36.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← directional_derivative_comp_1 (fun i j => (hcan i j _ (X.analytic_at_orbit_coordinates.maps hu)).differentiableAt) hau,
        directional_derivative_congr_2 (Filter.mem_of_superset (X.analytic_at_orbit_coordinates.isOpen.mem_nhds hu) bounded_field_representation_one), directional_derivative_const]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, ψ (a u) - ψ (a mem_subfield_of_algebraic_sequence) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a mem_subfield_of_algebraic_sequence) ε) (fun w => ψ w - ψ (a mem_subfield_of_algebraic_sequence)) a mem_subfield_of_algebraic_sequence isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a mem_subfield_of_algebraic_sequence)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [residue_weighted_subobject, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.analytic_at_orbit_coordinates.ind mem_subfield_of_algebraic_sequence hu2) ((global_bound_of_local_estimates.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have product_index_transfer := fin g r _ _ Y.U _ C X.Q X.D (a mem_subfield_of_algebraic_sequence) X.s X.exists_congruent_lift_of_small_coordinates 1 Y.mu hF
    ⟨⟨X.analytic_at_orbit_coordinates.is_open_1, X.analytic_at_orbit_coordinates.conv, hw0⟩, ⟨X.effective_nullstellensatz_int, X.cyclic_subspace_estimate⟩, fun w hw => ⟨⟨(X.exists_polynomial_relations_of_integral w hw).1, C.sub (X.eventually_forall_mem_valuation_ring w hw).1, fun j => by
      have := (X.exists_polynomial_relations_of_integral w hw).2 j
      rw [← (abv_100 w hw).1] at this
      exact this⟩, (X.eventually_forall_mem_valuation_ring w hw).2.1⟩, by rw [Matrix.one_mul, X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2, ← hG]; exact (X.val mem_subfield_of_algebraic_sequence hu2).2.2⟩
  simp only [hc] at product_index_transfer
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_loc_2874, h_le_3771⟩ := product_index_transfer hdn h_linIndep_16 hmem
  rw [X.derivation_bound_of_polynomial_system mem_subfield_of_algebraic_sequence hu2] at h_le_3771
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : conjugate_point_condition (g + r) (s ⊕ t) (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_loc_2874 _ (X.analytic_at_orbit_coordinates.maps hu), congrArg sym (X.derivation_bound_of_polynomial_system u hu)⟩
  obtain ⟨h_loc_12790, hsub, -⟩ := hn.exists_spanning_field_generators _ (hB mem_subfield_of_algebraic_sequence hu2)
  have g1 := (germ g r 𝔩 (sym (α mem_subfield_of_algebraic_sequence))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_on_ball
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) mem_subfield_of_algebraic_sequence (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α mem_subfield_of_algebraic_sequence))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_loc_6512 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := (h_arg_5111 g r 𝔩 _ h_loc_12790).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  refine ⟨𝔩, shifted_commutator_sandwich_eq_zero, fun u hu => by rw [mul_106, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_inj_21 : complex_family_condition_1 0 fun u (i : s) => Sum.elim (α u) (fun p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_local_family_growth s _ h_inj_21 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_local_family_growth s _ h_inj_21 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_le_3771 E exi_115
  rw [Fintype.card_coe] at hE
  omega

end is_admissible_matrix.holds_for_admissible_forms
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem finite_bound_of_analytic_continuity {infinite_place_bounds_1 : ℕ} :
    arithmetic_level_condition infinite_place_bounds_1 → analytic_continuity_condition_1 → admissible_weight → intermediate_field_matrix_condition_8 → analytic_coordinate_action_laws → analytic_differential_condition_12 → siegel_domain_cover_and_ideal_condition → continuous_differential_condition → analytic_continuity_condition_12 → theta_level_analytic_continuity_condition → complex_analytic_condition → commutator_as_sum_of_conjugation_differences infinite_place_bounds_1 := by
  intro good h_arg_9854 combine_algebra_blocks cl analytic_criterion bracket_map_of_fixed_vector lattice_span_locus_mono root weighted_support_of_submodule_expr h_arg_14445 least g
  have h_loc_9611 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := h_loc_9611 M hM hd
  have hB := combine_algebra_blocks g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ theta_coordinate_value_pow_four_transform g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, pol_110⟩ := hW.2.1
  obtain ⟨𝒰, h_loc_15676, h𝒰⟩ := exists_support_system (hB.off T1 (hWs _ pol_110))
  obtain ⟨c₀, hc₀⟩ := h_loc_15676.2 none
  obtain ⟨U, ⟨hΓ, h_mem_2487, hx⟩, hU, -⟩ := (lattice_span_locus_mono g r M c 𝒯 hG).2 𝒰 h_loc_15676 _ hc₀
  obtain ⟨hhom, hprime⟩ := bracket_map_of_fixed_vector _ _ (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_prime_4⟩ := (h_arg_9854 g r).2.1
  obtain ⟨P, hP, int_109, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_prime_4 T1 (hWs _ pol_110)).1).2.2.2 x (uniform_polynomial_of_prod_ne_zero h_loc_15676 hx0)
    rw [(h_prime_4 T1 (hWs _ pol_110)).2.1] at this
    exact this hrel) W hW ⟨T1, pol_110, hWs _ pol_110, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_mem_2216 : ∀ T ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰, scalar_tower_polynomial_comparison T ∈ U.Ω ∧ U.x (scalar_tower_polynomial_comparison T) = coe_div_eq_coeff_div (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_mem_2487, hx, Set.mem_preimage]
    simp only [sym_of_symmetric h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_loc_8795⟩ := weighted_support_of_submodule_expr _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := int_109 hz
    exact ⟨_, (h_mem_2216 T hT).1, (h_mem_2216 T hT).2⟩
  have h_subset_49 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 := fun p hp => by
    have := h_subset_49 p hp
    rwa [h_mem_2487] at this
  have hxp : ∀ v, U.x v = coe_div_eq_coeff_div (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_arg_14445 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.admissible_on_group γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_subset_49 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_loc_3015⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_loc_3015
  have h_mem_1894 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.exists_spanning_field_generators T hT).1, (hn.exists_spanning_field_generators T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_1894 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_1894 p hp, (h_loc_3015 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_loc_3015 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_loc_8795 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_subset_49 p hp) _ (h_mem_2216 T h3).1 (hpx.trans (h_mem_2216 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((analytic_criterion _ _).2 γ (U.valuation_compatibility_holds_2 γ hγ _ (h_subset_49 p hp))).2.1, ← hh, sym_of_symmetric (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.der_100 _ (h1 j)).2.1⟩, h2⟩

end is_admissible_matrix.holds_for_admissible_forms
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open differentiable_function_integral_estimate (arithmetic_index_condition matrix_bound_induction_step)

theorem metric_and_finite_place_bounds {infinite_place_bounds_1 : ℕ} (r : ObservableFiltrationHypotheses) (e : Ext) (go : arithmetic_level_condition infinite_place_bounds_1) : number_field_place_bound infinite_place_bounds_1 ∧ commutator_as_sum_of_conjugation_differences infinite_place_bounds_1 :=
  have differentiable_analytic_map : analytic_derivative_criterion := r.differentiable_analytic_map
  have multivariate_polynomial_condition_20 : analytic_differential_condition_12 := r.multivariate_polynomial_condition_20
  have analytic_differentiability_14 : coordinate_lift_compatibility := r.analytic_differentiability_14 e.complex_real_data e.matrix_vector_submodule
  have finite_analytic_condition_1 : special_linear_derivative_condition := r.finite_analytic_condition_1
  have analytic_differentiability_13 : siegel_domain_cover_and_ideal_condition := r.analytic_differentiability_13 e.hL2 e.group_field_condition e.continuous_group_condition e.analytic_matrix_condition_20 e.module_condition_1 e.analyticity e.adm_100 e.intermediate_field_matrix_2 finite_analytic_condition_1 multivariate_polynomial_condition_20 analytic_differentiability_14
  have polynomial_derivative_condition_2 : continuous_differential_condition := r.polynomial_derivative_condition_2
  have analytic_derivative_condition_47 : rational_coefficient_differential_condition := r.analytic_derivative_condition_47 e.analyticity e.analytic_polynomial_condition_51
  have analytic_derivative_condition_11 : theta_valuation_condition := r.analytic_derivative_condition_11 e.coordinate_polynomial_condition_10
  have matrix_differential_condition_7 : analytic_differentiation_hypothesis := r.matrix_differential_condition_7 e.analyticity e.coordinate_polynomial_condition_10 analytic_derivative_condition_47 analytic_derivative_condition_11
  have analytic_differential_relation_2 : analytic_extension_condition_21 := r.analytic_differential_relation_2 e.finite_index_condition_14 e.multivariate_polynomial_condition_85 e.finite_analytic_condition_5 e.box_dimension_divisibility e.dimension_eq e.dimension_eq_1 e.polynomial_data_16 polynomial_derivative_condition_2 matrix_differential_condition_7
  have finite_analytic_family_1 : differential_family_condition_1 := r.finite_analytic_family_1
  have differential_compat : analytic_derivative_condition_77 := r.differential_compat e.polynomial_differential_condition_4 e.finite_analytic_condition_5 e.dimension_eq_1
  have matrix_differential_condition_16 : analytic_zero_locus_closedness := analytic_continuation_condition_holds_3 e.adm_100 e.lie_103 differentiable_analytic_map multivariate_polynomial_condition_20 analytic_differentiability_14 analytic_differentiability_13 analytic_differential_relation_2 finite_analytic_family_1 differential_compat
  have analytic_continuity_12 : analytic_continuity_condition_3 := r.analytic_continuity_12 e.dedekind_valuation e.double_le_scaled_pow
  have continuous_matrix_action : analytic_continuity_condition_56 := r.continuous_matrix_action e.complex_real_data e.residue_submodule_spec_1 e.analytic_matrix_condition_20 analytic_continuity_12
  have analytic_differential_compatibility : analytic_differential_condition_19 := r.analytic_differential_compatibility e.binary_map_property_2 e.hJ2 e.analyticity
  have analytic_differential_condition_20 : analytic_differential_condition_52 := r.analytic_differential_condition_20 e.hJ1 e.hJ2 e.complex_real_data e.ring_differential_condition
  have analytic_regular_condition_2 : number_field_prime_condition_58 := r.analytic_regular_condition_2 e.continuous_group_condition analytic_differential_condition_20
  have analytic_derivative_compatibility : analytic_family_condition_8 := r.analytic_derivative_compatibility e.matrix_vector_submodule finite_analytic_condition_1 analytic_differentiability_14 analytic_differential_compatibility analytic_regular_condition_2 analytic_differential_relation_2
  have differentiability_condition_29 : lifted_coordinate_det_and_transformation := r.differentiability_condition_29 e.integral_polynomial_condition_33 e.analytic_matrix_condition_8 e.coordinate_independence e.family_independence_1
  have analytic_condition_9 : analytic_differentiability_hypothesis_1 := r.analytic_condition_9 e.hL2 e.group_field_condition e.continuous_group_condition e.analyticity e.analytic_family_independence_2 e.matrix_vector_submodule e.adm_100 analytic_differentiability_14 differentiability_condition_29
  have h_loc_2687 : invariant_form_derivative_condition := analytic_polynomial_differentiation e.analyticity e.analytic_family_independence_2 e.lie_103
  have analytic_differential_condition_95 : analytic_growth_condition_19 := r.analytic_differential_condition_95 e.lie_103 finite_analytic_family_1
  have h_loc_17326 := differential_bound_at_infinite_places go e.matrix_vector_submodule e.adm_100 e.analytic_family_independence analytic_differentiability_14 analytic_differentiability_13 analytic_derivative_compatibility differentiability_condition_29 analytic_condition_9 h_loc_2687 analytic_differential_condition_95 differential_compat
  have polynomial_identity_3 : analytic_continuation_condition := r.polynomial_identity_3
  have analytic_polynomial_condition_94 : arithmetic_valuation_hypothesis_3 := r.analytic_polynomial_condition_94 e.dedekind_valuation e.hJ1 e.complex_real_data e.differential_compatibility_5
  have hHT : weighted_degree_sequence_condition := r.hHT e.complex_real_data
  have coordinate_polynomial_condition_9 : analytic_polynomial_criterion_8 := r.coordinate_polynomial_condition_9 analytic_polynomial_condition_94 hHT e.polynomial_extension
  have analytic_polynomial_condition_121 : intermediate_field_span_condition_1 := r.analytic_polynomial_condition_121 e.analytic_differential analytic_polynomial_condition_94 hHT e.finite_differential_1 coordinate_polynomial_condition_9
  have analytic_polynomial_relation_6 : analytic_evaluation_condition_6 := r.analytic_polynomial_relation_6 e.hJ1 e.complex_real_data e.analytic_map_continuity_3 e.complex_derivative_eq e.polynomial_condition_2
  have analytic_continuity_23 : continuity_bound_condition := r.analytic_continuity_23
  have continuous_parameter_dependence : analytic_continuation_condition_29 := r.continuous_parameter_dependence e.hL2 e.group_field_condition e.continuous_group_condition e.analyticity analytic_differential_condition_20 analytic_continuity_12 analytic_continuity_23
  have matrix_polynomial_condition_4 : mv_polynomial_relation_condition := r.matrix_polynomial_condition_4 analytic_polynomial_condition_94 hHT
  have analytic_continuity_21 : differential_and_entire_of_lift := r.analytic_continuity_21 e.residue_submodule_spec_1
  have analytic_condition_12 : rel_101 := r.analytic_condition_12 e.dedekind_valuation e.double_le_scaled_pow e.complex_real_data e.norm_continuity e.polynomial_extension analytic_continuity_21
  have analytic_polynomial_condition_89 : place_averaging_of_connected_invariant_open := r.analytic_polynomial_condition_89 hHT matrix_polynomial_condition_4 analytic_condition_12
  have matrix_submodule_condition_23 : valuation_bound_apply_pair := r.matrix_submodule_condition_23
  have submodule_group_condition_4 : polynomial_comparison_conclusion := r.submodule_group_condition_4
  have matrix_polynomial_condition_8 : polynomial_comparison_hypothesis_1 := r.matrix_polynomial_condition_8 e.hJ1 analytic_differential_condition_20
  have analytic_differentiability : analytic_derivative_hypothesis_1 := r.analytic_differentiability e.analytic_continuity_24 e.residue_submodule_spec_1 e.hK2 analytic_derivative_condition_47
  have analytic_differentiability_3 : rational_coefficient_bound := r.analytic_differentiability_3 e.dedekind_valuation
  have polynomial_coordinate_condition : equivariant_tensor_projection := r.polynomial_coordinate_condition analytic_polynomial_condition_94 hHT analytic_condition_12
  have polynomial_relation_condition_91 : fixed_tensor_mod_stable_subspace := r.polynomial_relation_condition_91 e.dedekind_valuation e.hJ1 e.complex_real_data e.differential_compatibility_5 analytic_differentiability analytic_differentiability_3 analytic_continuity_21 polynomial_coordinate_condition
  have torsion_points : TorsionPoints_1 := r.torsion_points
  have hD0 : padic_field_derivation := r.hD0 torsion_points analytic_polynomial_condition_89 submodule_group_condition_4 matrix_polynomial_condition_8 polynomial_relation_condition_91
  have multivariate_polynomial_relation_5 : difference_span_invariance := r.multivariate_polynomial_relation_5 analytic_continuity_21 analytic_polynomial_condition_121
  have polynomial_condition_6 : singleton_height_bound_iff := r.polynomial_condition_6 analytic_polynomial_condition_89 matrix_submodule_condition_23 submodule_group_condition_4 matrix_polynomial_condition_8 polynomial_relation_condition_91 hD0 multivariate_polynomial_relation_5
  have matrix_differential_condition_2 : abs_re_weight_of_im_growth := r.matrix_differential_condition_2 e.ring_differential_condition
  have polynomial_compatibility : invariant_linear_form_sq_le_pairing := r.polynomial_compatibility e.hJ1 analytic_polynomial_condition_121 polynomial_coordinate_condition
  have multivariate_polynomial_condition_84 : continuous_action_condition := r.multivariate_polynomial_condition_84 e.dedekind_valuation e.hJ1 e.complex_real_data analytic_differential_condition_20 analytic_differentiability matrix_differential_condition_2 analytic_continuity_21 analytic_polynomial_condition_121 polynomial_compatibility
  have polynomial_compatibility_6 : polynomial_differentiation_condition_1 := r.polynomial_compatibility_6 analytic_polynomial_condition_89 analytic_polynomial_condition_121 matrix_submodule_condition_23 matrix_polynomial_condition_8 multivariate_polynomial_condition_84
  have entry_polynomial_compatibility : analytic_polynomial_condition_37 := r.entry_polynomial_compatibility torsion_points
  have finite_index_condition_56 : height_bound_condition_3 := r.finite_index_condition_56 torsion_points entry_polynomial_compatibility
  have intermediate_field_valuation_5 : number_field_valuation_criterion := r.intermediate_field_valuation_5 e.scalar_field_condition e.group_field_condition torsion_points finite_index_condition_56
  have h_loc_11161 : theta_level_analytic_continuity_condition := polynomial_analytic_continuity e.hL2 e.group_module_condition_3 e.scalar_field_condition e.group_field_condition e.continuous_group_condition e.analytic_matrix_condition_20 e.analytic_matrix_condition_3 e.analytic_continuity_19 e.analyticity e.finite_type_condition_10 e.polynomial_condition_2 analytic_polynomial_condition_121 analytic_polynomial_relation_6 continuous_parameter_dependence polynomial_condition_6 polynomial_compatibility_6 intermediate_field_valuation_5
  have continuous_analytic_extension : valuation_extension_hypothesis_5 := r.continuous_analytic_extension e.hL2 e.polynomial_continuity_10 e.group_module_condition_3 e.common_zeros_bound e.group_field_condition e.continuous_group_condition
  have analytic_continuity_bound_6 : subgroup_condition_on_adjugate_det_image := r.analytic_continuity_bound_6 e.dedekind_valuation e.lie_103 e.residue_submodule_spec_1 matrix_differential_condition_7
  have continuous_evaluation : upper_half_plane_of_theta_level := r.continuous_evaluation e.period_coordinates_2 e.trace_nondegenerate e.group_field_condition
  have continuous_composition : padic_subfield_on_span_of_upper_half_plane := r.continuous_composition e.dedekind_valuation e.double_le_scaled_pow e.scalar_field_condition
  have analytic_differentiability_6 : tagged_matrix_inverse_separation_condition := r.analytic_differentiability_6 e.coefficient_norm_4 e.trace_nondegenerate
  have continuous_restriction : commutant_and_common_kernel_condition := r.continuous_restriction e.period_coordinates_2 e.trace_nondegenerate
  have continuous_analytic_family_1 : continuous_extension_condition_15 := r.continuous_analytic_family_1 e.scalar_field_condition e.analytic_matrix_condition_20 e.analytic_continuity_19 analytic_differentiability_6 continuous_restriction
  have measure_continuity_1 : polynomial_filtration_condition_2 := r.measure_continuity_1 e.scalar_field_condition e.group_field_condition e.analytic_matrix_condition_20 e.analytic_matrix_condition_3 continuous_analytic_family_1
  have h_loc_24862 : number_field_polynomial_height_condition_6 := polynomial_relation_condition_holds_4 e.dedekind_valuation e.box_dimension_divisibility e.admissible_form_matrix_condition e.submodule_independence e.adjoint_neg_eigenvalue polynomial_identity_3 polynomial_derivative_condition_2 h_loc_11161 continuous_analytic_extension analytic_continuity_bound_6 continuous_evaluation continuous_composition measure_continuity_1
  have admissible_metric_condition := metric_bound_of_polynomial_height e.hN1 e.polynomial_valuation_data e.finite_type_condition_1 e.finite_type_compatibility e.finite_type_bound_2 e.polynomial_data_11 e.matrix_vector_submodule_2 e.finite_index_condition_13 e.finite_index_condition_46 e.analytic_continuity_2 continuous_matrix_action h_loc_17326 h_loc_24862
  have h_loc_19038 : analytic_continuity_condition_12 := analytic_continuity_condition_holds_8 e.finite_index_condition_14 e.multivariate_polynomial_condition_85 e.box_dimension_divisibility e.admissible_form_matrix_condition e.residue_submodule_spec_1 e.dimension_eq e.polynomial_data_16 e.submodule_norm_bounds
  have analytic_continuity : complex_analytic_condition := r.analytic_continuity e.hL2 e.period_coordinates_2 e.group_module_condition_3 e.scalar_field_condition e.group_field_condition e.analytic_matrix_condition_20 e.analytic_matrix_condition_3 e.analytic_continuity_19
  have admissible_dimension_condition := finite_bound_of_analytic_continuity go e.module_condition_1 e.adm_100 e.intermediate_field_matrix_2 e.analyticity multivariate_polynomial_condition_20 analytic_differentiability_13 polynomial_derivative_condition_2 h_loc_19038 h_loc_11161 analytic_continuity
  ⟨admissible_metric_condition, admissible_dimension_condition⟩

end is_admissible_matrix.holds_for_admissible_forms
end
end

