import P.IsIntegralOfPrimeLocalTests_M84766
import P.MulVolumeBallLeLintegralOfCircleAverag_M87196
import P.ExistsUniformResidueBound_M58449

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Matrix Complex Metric Filter Topology MeasureTheory
open W (BoundedCentralizerWitness isi_100)
open polynomial_differentiation_condition_1 (deriv_div_sub_of_eigenvectors ad_intertwine_mul_vec monomial_parameter_count_condition zilber_pink_height_conjecture prime_power_residue_ring finite_fiber_closure scale_dominance_valuation_extension analytic_parameter_condition_1 field_integral_degree_bound_condition integrability_condition Mie_100 lie_word_measure_condition)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
variable {D : IsHypersurfacePresentation} {gp : prime_power_residue_ring}

theorem eq_zero_of_recursive_divisibility : D.co D.y₀ D.y₀ = 0 := by
  have := L.normalized_pairing_eq D.mem (L.block_diagonal_adjoint_zero D.mem).1
  rw [← (L.block_diagonal_adjoint_zero D.mem).2] at this
  rw [this]; ext i; simp [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, block_mem_lie_algebra_iff]
theorem triple_iterate_le_of_ack_bound {k τ a B : ℝ} (h : k * τ ^ 2 = 1) (t : 0 < τ) (b : 0 < B) : √a < B * τ ↔ k * a < B ^ 2 := by
  rw [Real.sqrt_lt' (by positivity), mul_pow, ← mul_lt_mul_iff_left₀ (pow_pos t 2) (b := k * a), mul_right_comm, h, one_mul]
theorem continuous_projection_det : Continuous fun p : transform_compatible D.n ℝ × complex_coordinate_condition D.n ℂ => (D.exi_101 D.y₀ * p.1.map ofReal * D.e2 p.2 * D.exi_101 D.y₀ + (1 - D.exi_101 D.y₀)).det :=
  ((((continuous_const.matrix_mul (continuous_fst.matrix_map continuous_ofReal)).matrix_mul
    (analytic_on_complex_ball.P.negated_matrix_parameter_bound.comp continuous_snd)).matrix_mul continuous_const).add continuous_const).matrix_det
def eigenvalue_valuation_eq_of_integral_left_mul (gp : prime_power_residue_ring) (D : IsHypersurfacePresentation) (g : compatible_transform_monoid gp D) : Mie_100 D.n := g.1
theorem exists_left_invariant_measure_map [MeasurableSpace (compatible_transform_monoid gp D)] [BorelSpace (compatible_transform_monoid gp D)] {ν} (h : lie_word_measure_condition D ν) : ∃ μ : Measure (compatible_transform_monoid gp D), μ.IsMulLeftInvariant ∧
    MeasurableEmbedding (eigenvalue_valuation_eq_of_integral_left_mul gp D) ∧ μ.map (eigenvalue_valuation_eq_of_integral_left_mul gp D) = ν := by
  have em := IsClosedEmbedding.measurableEmbedding (f := eigenvalue_valuation_eq_of_integral_left_mul gp D) (gp D).1.isClosedEmbedding_subtypeVal
  have e := (em.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_of_superset (mem_ae_iff.2 h.1)
    fun g hg => ⟨⟨g, hg⟩, rfl⟩))
  refine ⟨_, ⟨fun g => em.map_injective ?_⟩, em, e⟩
  have := h.2.1 g g.2
  rw [← e] at this
  exact (Measure.map_map em.measurable (measurable_const_mul g)).trans ((Measure.map_map (Continuous.measurable
    (f := fun a : Mie_100 D.n => ((g.1 * of a : transform_compatible D.n ℝ) : Mie_100 D.n)) (continuous_const_mul g.1)) em.measurable).symm.trans this)

variable {e : ℕ} {d : Fin 2 → ℕ} {S : GermExpressionBound (compatible_transform_monoid gp D) D.X e d} {l : complex_coordinate_condition D.n ℂ →L[ℂ] (Fin e → ℂ)}
theorem optional_place_transition (cn : smooth_continuity_condition_2) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (J : S.WeightedAutomorphyFactor (fun g x => ad_intertwine_mul_vec D g x) fun x => sum_100 D x) (mixed_anticommutator_eq_scaled_delta : S.y.1 = D.y₀) :
    ∀ g : compatible_transform_monoid gp D, ad_intertwine_mul_vec D (g⁻¹).1 S.y = star (ad_intertwine_mul_vec D g S.y) := fun g => by
  have com_109 : exists_bounded_integer_kernel_generators D S.y = 1 := by simp [exists_bounded_integer_kernel_generators, mixed_anticommutator_eq_scaled_delta, eq_zero_of_recursive_divisibility, IsHypersurfacePresentation.e2, L.ad_zero_2]
  have a := ((norm_lt_one_of_trace_bounds D _ S.y.2).2.2.1 _ (g⁻¹ • S.y).2).2.2.2 _ (bounded_relation_complexity_of_section_coordinate g)
  have b := J.exi_104 g (g⁻¹ • S.y)
  rw [show g.1 *ᵥ (g⁻¹ • S.y).1 = S.y.1 from congrArg Subtype.val (smul_inv_smul g S.y),
    ((norm_lt_one_of_trace_bounds D (g.1 *ᵥ S.y.1) (g • S.y).2).2.2.1 _ S.y.2).1, com_109, analytic_on_complex_ball.P.automorphy_factor_one cn (y := g.1 *ᵥ S.y.1) (g • S.y).2,
    analytic_on_complex_ball.P.automorphy_factor_one cn (g⁻¹ • S.y).2, star_one, one_mul] at a
  rw [smul_inv_smul] at b
  exact b.trans (inv_eq_of_mul_eq_one_right a)
theorem exists_uniform_theta_exponent [MeasurableSpace (compatible_transform_monoid gp D)] (em : MeasurableEmbedding (eigenvalue_valuation_eq_of_integral_left_mul gp D)) :
    ∀ x : D.X, Measurable fun g : compatible_transform_monoid gp D => ad_intertwine_mul_vec D (g⁻¹).1 x := fun x => by
  have contract_wedge : (fun (g : Mie_100 D.n) i j => (of g)⁻¹ i j) ∘ eigenvalue_valuation_eq_of_integral_left_mul gp D = fun g => eigenvalue_valuation_eq_of_integral_left_mul gp D g⁻¹ := rfl
  have m : Measurable fun g : compatible_transform_monoid gp D => eigenvalue_valuation_eq_of_integral_left_mul gp D g⁻¹ := by rw [← contract_wedge]; exact inst_matrix_inverse_regularity.comp em.measurable
  have c : Continuous fun a : transform_compatible D.n ℝ => ad_intertwine_mul_vec D a x := (continuous_projection_det.comp (Continuous.prodMk_left (D.co D.y₀ x)) :)
  have c' : Continuous fun a : Mie_100 D.n => ad_intertwine_mul_vec D a x := c
  exact (c'.measurable.comp m :)
theorem isa_101 (hA : ∀ x, S.A x = l (D.co D.y₀ x)) : Continuous fun g : compatible_transform_monoid gp D => S.A (g • S.y) := by
  simp only [hA]
  exact l.continuous.comp (((L.hypersurface_analytic_matrix_condition D).1 D.y₀ (frame_residual D).2).1.comp_continuous
    (continuous_subtype_val.matrix_mulVec continuous_const) fun g => (g • S.y).2)
theorem exists_uniform_bound_of_bounded_displacement (cn : smooth_continuity_condition_2) (hq : ∀ x z, S.q x z = √(deriv_div_sub_of_eigenvectors D x z)) :
    ∀ R, ∃ M, ∀ (s : compatible_transform_monoid gp D) (z : D.X), S.q S.y (s • S.y) ≤ R → ‖ad_intertwine_mul_vec D s z‖ ≤ M := fun R => by
  obtain ⟨B, _, b, -⟩ := (cn D).2.2.2.2
  obtain ⟨M, hM⟩ := ((((gp D).2.2.2.2 _ S.y.2).1 (R ^ 2)).prod (isCompact_closedBall 0 B)).exists_bound_of_continuousOn
    continuous_projection_det.continuousOn
  exact ⟨M, fun s z h => hM (s, D.co D.y₀ z) ⟨⟨s.2, (Real.sqrt_le_iff.1 ((hq _ _).ge.trans h)).2⟩,
    mem_closedBall_zero_iff.2 (b _ z.2).2.2.2.2⟩⟩
theorem eventually_exists_algebraic_model (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (hA : ∀ x, S.A x = l (D.co D.y₀ x)) (mixed_anticommutator_eq_scaled_delta : S.y.1 = D.y₀) :
    ∀ a : ℂ, ‖a‖ = 1 → ∃ r : compatible_transform_monoid gp D, r • S.y = S.y ∧ ∀ x, S.A (r • x) = a • S.A x := fun a h => by
  have b := (norm_lt_one_of_trace_bounds D D.y₀ (frame_residual D).2).2.2.2 (-a.arg)
  rw [← L.ad_smul_of_comm_ring, show exp (-((-a.arg : ℝ) * I)) = a by simpa [h] using norm_mul_exp_arg_mul_I a] at b
  exact ⟨⟨_, (gp D).2.1 _⟩, base_coordinates_injective ((b _ S.y.2).trans (by rw [mixed_anticommutator_eq_scaled_delta, eq_zero_of_recursive_divisibility, smul_zero])), fun x => by
    rw [hA, hA, ← map_smul]; exact congrArg l (b _ x.2)⟩

theorem proj (cn : smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nu : finite_fiber_closure) (cl : scale_dominance_valuation_extension) (ha : analytic_parameter_condition_1) (ke : field_integral_degree_bound_condition) : integrability_condition :=
    fun D => by
  obtain ⟨e, d, S, l, hy, hq, -, -, hA, -, J, hχ⟩ := map_aeval_eq_zero_of_ker_le tr norm_lt_one_of_trace_bounds gp nu cl (D := D) (t := fun _ => 1)
    ⟨fun _ => ⟨bounded_relation_complexity_of_section_coordinate (1 : compatible_transform_monoid gp D), mul_one _, one_mulVec _, (frame_residual D).2⟩, fun v _ h => L.mat_110 ((one_mulVec v).symm.trans (h 0))⟩
  replace J := J cn
  obtain ⟨ch, -⟩ := matrix_reduction_of_auxiliary_bounds D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨C, hC⟩ := ke D ν hν
  let _ : MeasurableSpace (compatible_transform_monoid gp D) := borel _
  have : BorelSpace (compatible_transform_monoid gp D) := ⟨rfl⟩
  obtain ⟨μ, _, em, rfl⟩ := exists_left_invariant_measure_map (gp := gp) hν
  have c0 := S.annihilate_creation_prod_of_vanish
  have mixed_anticommutator_eq_scaled_delta : S.y.1 = D.y₀ := congrArg _ hy
  have analytic_jet_coordinates : ∀ g : compatible_transform_monoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨R, c, hR⟩ := hC ε hε
  obtain ⟨B, constantZero_1, vector_submodule_of_matrix⟩ : ∃ B : ℝ, 0 < B ∧ R ≤ B ^ 2 := ⟨|R| + 1, by positivity, by nlinarith [le_abs_self R, abs_nonneg R]⟩
  obtain ⟨c₂, h₂⟩ := eventually_exists_inverse_sqrt_scale (small (3 * (S.c * B)) one_pos)
  refine ⟨(3 * (S.c * B)) ^ 2, max c c₂, fun k hk Φ m b => ?_⟩
  obtain ⟨τ, t0, t1, t2, -⟩ := h₂ k (le_of_max_le_right hk)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := hR k (le_of_max_le_left hk)
  have p0 : 0 < S.c * (B * τ) := by positivity
  clear hC hR hν h₂
  rw [em.integrable_map_iff] at shifted_commutator_sandwich_eq_zero
  simp only [em.setIntegral_map, em.integral_map] at mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  rw [← mixed_anticommutator_eq_scaled_delta] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := J.proj (optional_place_transition cn norm_lt_one_of_trace_bounds J mixed_anticommutator_eq_scaled_delta) (exists_uniform_theta_exponent em) (isa_101 hA) (exists_uniform_bound_of_bounded_displacement cn hq) (eventually_exists_algebraic_model norm_lt_one_of_trace_bounds hA mixed_anticommutator_eq_scaled_delta) (k := k) (μ := μ)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) p0 (by linarith)
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZero_1 t0) shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection (le_trans (setIntegral_mono_set shifted_commutator_sandwich_eq_zero.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => vector_submodule_of_matrix.trans (le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((triple_iterate_le_of_ack_bound t2 t0 constantZero_1).2 o))))) scaled_product_le_scaled_sq) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (analytic_on_complex_ball.P.pull_differentiable_germ_iff ch).2 fun v wed_100 => ?_, fun h mul_height_le_exp_of_log_height => ?_⟩
  · obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, K, K1, K2, prime_level_subgroup_1⟩ := analytic_on_complex_ball.P.mab_100 ch wed_100
    obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(deriv_div_sub_of_eigenvectors D S.y x)) ((continuous_sub_right _).dotProduct
      (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
    have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
      by_cases ha : a ∈ ball v r
      exacts [⟨⟨_, K1 (prime_level_subgroup_1 ha)⟩, fun _ => rfl⟩, ⟨frame_residual D, fun n => (ha n).elim⟩]
    choose p hp using this
    exact ((u1 _ p v r T tendsto_inv_pow_at_top_zero (fun g => (((analytic_on_complex_ball.P.pull_differentiable_germ_iff ch).1 (analytic_on_complex_ball.P.automorphy_factor_mem cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
      congrArg (ad_intertwine_mul_vec D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, prime_level_subgroup_1 ha, rfl⟩).congr_of_eventuallyEq
      (mem_of_superset (ball_mem_nhds v tendsto_inv_pow_at_top_zero) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt
  obtain ⟨v1, v2, v3⟩ := mem_subfield_of_algebraic_sequence ⟨h, mul_height_le_exp_of_log_height⟩
  rw [← ex] at v1 v3
  clear u1 mem_subfield_of_algebraic_sequence shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  refine ⟨(congrArg (isi_100 D k U) (analytic_jet_coordinates ⟨h, mul_height_le_exp_of_log_height⟩)).ge.trans ((J.isi_100 ⟨h, mul_height_le_exp_of_log_height⟩ _ k).trans_le v1),
    fun i y my => (ex ((⟨h, mul_height_le_exp_of_log_height⟩ : compatible_transform_monoid gp D) • ⟨y, my⟩)).trans
    ((v2 (fun g => i g g.2) _).trans (congrArg _ (ex ⟨y, my⟩).symm)), fun φ δ ⟨ψ, p1, p2⟩ projection_eq_of_bracket_eq_zero => ?_⟩
  have sub : ball (0 : Fin e → ℂ) (3 * (S.c * (B * τ))) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have lt : ∀ x : D.X, S.q S.y x < 3 * (S.c * (B * τ)) → k * deriv_div_sub_of_eigenvectors D D.y₀ x < (3 * (S.c * B)) ^ 2 := fun x o =>
    (triple_iterate_le_of_ack_bound t2 t0 (by positivity)).1 (by rw [← mixed_anticommutator_eq_scaled_delta, ← hq]; linarith)
  have mp := fun a ha => lt _ ((S.chart_distance_le_norm (sub ha)).trans_lt (mem_ball_zero_iff.1 (show a ∈ _ from ha)))
  have := v3 (fun a => φ (S.χ a)) δ ((p1.comp ((differentiableOn_pi.2 fun i => hχ (fun y => D.co D.y₀ y i)
    ⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).mono sub) fun a ha =>
      ⟨_, ⟨(S.χ a).2, mp a ha⟩, rfl⟩).congr fun a ha => p2 _ ⟨(S.χ a).2, mp a ha⟩) fun g o => by
    replace o := Set.mem_Iio.1 o
    have o' := mul_lt_mul_of_pos_left o c0
    have ist_100 := (S.exi_104 (x := g • S.y) (by linarith)).2
    simp only [ist_100]
    rw [analytic_jet_coordinates, mixed_anticommutator_eq_scaled_delta]
    exact projection_eq_of_bracket_eq_zero g g.2 (by rw [← analytic_jet_coordinates]; exact lt _ (by nlinarith [S.c1, mul_pos constantZero_1 t0]))
  rwa [S.chart_zero, analytic_jet_coordinates, mixed_anticommutator_eq_scaled_delta] at this
end finite_scale_index.filtration_degree_additivity
