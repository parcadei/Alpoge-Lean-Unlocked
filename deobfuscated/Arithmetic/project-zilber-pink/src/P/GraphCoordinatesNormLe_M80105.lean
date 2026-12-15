import P.EventuallyAndOfFieldExtensions_M41895

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.F.PeriodGrowthBounds
open Matrix Complex Filter Topology finite_scale_index finite_scale_index.N finite_scale_index.IsHypersurfacePresentation Sym_100.B finite_scale_index.N.AnalyticDerivatives finite_scale_index.N.AnalyticContinuity_13 finite_scale_index.N.AnalyticPolynomialMaps Metric
open SiegelGeometry.Count_1 (matrix_intertwines_complexification)
variable {D : IsHypersurfacePresentation} (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) {x₀ : complex_coordinate_condition D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.CompactDomainData} {k M : ℕ} {ξ : Fin k → complex_coordinate_condition D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (mem_of_iterate_smul_relation : N.theta_locus_cardinality_criterion) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {η : ℝ}
  (eta_pos : 0 < η) {Θ : (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ → κ → ℂ}
  (ana_103 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (scaled_observable_preserves_invariant_tensors : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
    SiegelGeometry.HomogeneousEliminationData (Θ (fun j => SiegelGeometry.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem graph_coordinates_norm_le (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖graph_coordinates a ℂ ((2 * M : ℂ) • z) + (2 * I) • block_mem_lie_algebra_iff y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : complex_coordinate_condition D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => graph_coordinates a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • block_mem_lie_algebra_iff p.2) (Continuous.continuousOn (by
        have := (graph_coordinates a ℂ).continuous_of_finiteDimensional
        unfold block_mem_lie_algebra_iff
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [graph_coordinates_eq_sum, block_mem_lie_algebra_iff, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include weighted_projectors_mul_inverse h₀ mem_of_iterate_smul_relation hM eta_pos ana_103 scaled_observable_preserves_invariant_tensors
include hξ in
theorem exists_local_section_bounds : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (matrix_intertwines_complexification '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), local_section_family_1 (analytic_at_subalgebra q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ y →
      SiegelGeometry.HomogeneousEliminationData (F (matrix_intertwines_complexification ζ)) (θ y) := by
  obtain ⟨ψ, r₁, tendsto_inv_pow_at_top_zero, hψ⟩ := exists_bounded_degree_map weighted_projectors_mul_inverse h₀ hξ mem_of_iterate_smul_relation eta_pos (a := a) scaled_observable_preserves_invariant_tensors
  clear scaled_observable_preserves_invariant_tensors mem_of_iterate_smul_relation
  refine ⟨min r₁ η, lt_min tendsto_inv_pow_at_top_zero eta_pos, fun r tendsto_inv_pow_at_top_zero r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => eta_100 (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨bracket_quadratic_form_le, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, matrix_intertwines_complexification, sub_add_cancel]⟩
      rw [matrix_intertwines_complexification, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at bracket_quadratic_form_le hu
    have l := fun i => analytic_local_inverse_exponential (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨evr_100, blm_100, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := analytic_germ_iff_analytic_at.2 analyticAt_id
    have e' : (fun i => eta_100 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => eta_100 (q (Fin.natAdd a.m i))) q :=
      analytic_germ_iff_analytic_at.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      analytic_germ_iff_analytic_at.1 fun j => analyticAt_const.mul (c _)
    refine (analytic_germ_iff_analytic_at.2 ((ana_103 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (evr_100.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans bracket_quadratic_form_le)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at blm_100
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * matrix_intertwines_complexification ζ (Fin.castAdd k j)) =
        fun j => SiegelGeometry.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [SiegelGeometry.ex, matrix_intertwines_complexification, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (integer_exponent_data hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => eta_100 (matrix_intertwines_complexification ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, matrix_intertwines_complexification, sub_add_cancel] using (analytic_local_inverse_exponential (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem exists_derivation_localization_2 (sl : filtration_analytic_differential_condition) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, DirectSumDecomposition θ (rel_101 a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, real_pair_transform_condition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, real_pair_transform_condition D (G a ξ p) x₀ x → real_pair_transform_condition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, tendsto_inv_pow_at_top_zero, hr⟩ := exists_local_section_bounds weighted_projectors_mul_inverse h₀ hξ mem_of_iterate_smul_relation hM eta_pos ana_103 scaled_observable_preserves_invariant_tensors
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1⟩ := exists_between (lt_min tendsto_inv_pow_at_top_zero (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ := hr r tendsto_inv_pow_at_top_zero r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := graph_coordinates_norm_le (a := a) hM B
  clear hr scaled_observable_preserves_invariant_tensors ana_103 sl
  have integral_projection_criterion := product_automorphism_of_fixed_vectors a weighted_projectors_mul_inverse h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 tendsto_inv_pow_at_top_zero), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    graph_coordinates a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, real_pair_transform_condition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ real_pair_transform_condition D (G a ξ (P M r ζ)) x₀ (field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀) ∧
      ‖field_range_le_of_ratios_generate (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => theta_conjugation_of_local_sections a ξ (local_sections_pair M r h).1 (local_sections_pair M r h).2, fun _ => integral_projection_criterion _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => constraint_indicator_product q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, graph_coordinates_eq_sum, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [add_head_shift M r ζ (congrFun h), translate_eq_phase_mul a ξ weighted_projectors_mul_inverse, linear_combination_smul]
    rfl
  · obtain ⟨evr_100, blm_100, def_100, -⟩ := box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht
    exact ⟨fun j => ⟨(evr_100 j).1, (evr_100 j).2.trans (by linarith)⟩, fun i => (def_100 i).trans c1, hc _ t _ blm_100 b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (projection_continuous M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => projection_injective r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ w' _ x).1 ((valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ w _ x).2 u)) u)),
      fun y => joint_observable_filtration _ _ (box hM e' tendsto_inv_pow_at_top_zero r1.2.2.le ht).2.2.2 (mab_100 hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e tendsto_inv_pow_at_top_zero r1.2.2.le ht).1 j).1, (mab_100 hM e).2⟩
  · obtain ⟨ζ, e⟩ := projection_surjective_1 r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (valuation_of_directional_difference weighted_projectors_mul_inverse h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := integral_generator_mod_prime weighted_projectors_mul_inverse h₀ (integral_projection_criterion _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ eta_pos ana_103 scaled_observable_preserves_invariant_tensors in
theorem exists_cover_by_direct_decompositions (sl : filtration_analytic_differential_condition) (norm_sq_mul_pow_le_sum_of_squares : compact_domain_coordinate_bound) (scaled_observable_preserves_invariant_tensors : polynomial_method_hypothesis_1) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.CompactDomainData) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (complex_coordinate_condition D.n ℝ)), (∀ i, DirectSumDecomposition θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := norm_sq_mul_pow_le_sum_of_squares D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, DirectSumDecomposition θ (rel_101 a B s) by
    obtain ⟨η, eta_pos, Θ, ana_103, m⟩ := scaled_observable_preserves_invariant_tensors D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := exists_derivation_localization_2 weighted_projectors_mul_inverse (a.exists_finite_valuation_cover_2.2 hx) mem_of_iterate_smul_relation hM eta_pos ana_103 m sl B
    exact ⟨s, nhdsWithin_mono _ a.exists_finite_valuation_cover_2.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.exists_finite_valuation_cover_2.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => rel_101 a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end PolynomialMethods.F.PeriodGrowthBounds
