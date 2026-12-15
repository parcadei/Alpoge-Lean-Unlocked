import P.FieldRangeLeOfRatiosGenerate_M69175

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Metric Filter Topology Set

def real_function_family_finset_condition : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε

theorem valuation_of_transcendence_basis {m : ℕ} {w : Fin m → ℂ} (hw : w ∈ ball 0 2) (j : Fin m) {t : ℂ} (ht : t ∈ ball 0 2) :
    Function.update w j t ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff two_pos] at *
  intro k
  by_cases h : k = j
  · subst h; simpa using ht
  · simpa [h] using hw k

namespace GermExpressionBound
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : GermExpressionBound G X e d)

theorem polynomial_expression_bound_map_of_monomials : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)) (β : ℝ), 0 < β ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ β * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ β ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have lie_bracket_intertwining : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, ∑ i, S.B i (b i) = a := fun a => let ⟨b₀, b₁, h⟩ := S.lie_bracket_intertwining a
    ⟨(piFinTwoEquiv fun i => Fin (d i) → ℂ).symm (b₀, b₁), by simpa [Fin.sum_univ_two] using h⟩
  choose b hb using lie_bracket_intertwining
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have s0 : 0 ≤ ∑ j, ‖b' j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, ‖T‖ + ∑ j, ‖b' j‖ + 1,
    by positivity, fun a => ⟨?_, ?_⟩, fun w => (T.le_opNorm w).trans (by gcongr; linarith), fun j => ⟨?_, ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, ← Finset.smul_sum, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · linarith [Finset.single_le_sum (f := fun j => ‖b' j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j), norm_nonneg T]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

variable [ContinuousMul G] {η R : ℝ}
theorem exists_smul_of_nearby {V : Set G} (tuple_valuation_approximation_condition : IsOpen V) (half_support_integral : 1 ∈ V) : ∃ δ > 0, ∀ p, S.q S.y p ≤ δ → ∃ g ∈ V, g • S.y = p := by
  obtain ⟨δ, δ0, h⟩ := S.valuation_bound_of_derivation_stability (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => tuple_valuation_approximation_condition.preimage (continuous_mul_const κ)) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) (x := g⁻¹) (inv_smul_eq_iff.2 hg.symm) (by simpa using half_support_integral)
  refine ⟨δ, δ0, fun p hp => ?_⟩
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨κ, (hκ : _ = _), h'⟩ := mem_iUnion₂.1 (h g hp)
  exact ⟨g * κ, h', by rw [mul_smul, hκ]⟩

theorem exists_column_choice_for_det_product (ap : real_function_family_finset_condition) (hη : 0 < η) (hR : 0 < R) : ∃ R', ∀ ε > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
    ∀ Ω (ι : Type) s L DifferentialGeneratingSystem (f : ι → X → ℂ), S.OrbitChartFamily Ω η (τ ^ 2) s L DifferentialGeneratingSystem f → (∀ x, S.q S.y x ≤ 1 → x ∈ Ω) →
    (∀ a, ∀ x ∈ L a, S.q S.y x ≤ R' * τ → ‖f a x‖ ≤ 1) → ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧
      ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - φ (S.A z)‖ ≤ ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨m, i, b, T, T', β, h_ne_zero_720, hT, coordinate_not_mem, hb⟩ := S.polynomial_expression_bound_map_of_monomials
  obtain ⟨ρ, family_projection_1, h_loc_7310, hρ⟩ := S.eventually_analytic_orbit_relation
  obtain ⟨B, hB⟩ : ∃ B, B = S.c * R * (β * 2) := ⟨_, rfl⟩
  have constantZero_1 : 0 < B := by rw [hB]; positivity
  refine ⟨S.c * (B + 2 * S.c), fun ε hε => ?_⟩
  obtain ⟨δ₁, d1, hap⟩ := ap m (ε / 2) (by positivity)
  obtain ⟨δ, d0, h_loc_7169, ho⟩ := S.factorial_bound_absorption hη (lt_min d1 (half_pos hε))
  obtain ⟨V, tuple_valuation_approximation_condition, half_support_integral, hV⟩ := split (hρ (δ / 2 / B) (by positivity))
  obtain ⟨r₀, tendsto_inv_pow_at_top_zero, hr⟩ := S.nb.mem_iff.1 (tuple_valuation_approximation_condition.mem_nhds half_support_integral)
  obtain ⟨δ₂, d2, hs⟩ := S.exists_smul_of_nearby tuple_valuation_approximation_condition half_support_integral
  refine ⟨δ, d0, h_loc_7169, ?_⟩
  filter_upwards [ho, small B d2, small B family_projection_1, small 1 one_pos, small 1 tendsto_inv_pow_at_top_zero, small (S.c * S.c) (half_pos d0),
    small (S.c * B) one_pos, small (S.c * R) one_pos, self_mem_nhdsWithin] with τ ho t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization (t0 : 0 < τ)
    Ω ι s L DifferentialGeneratingSystem f W h_mem_2487 hf
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have com_109 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have finite_intersection_property : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h com_109.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ finite_intersection_property _ ((coordinate_not_mem w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.chart_distance_le_norm h).trans n⟩
  have wed_100 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ min δ₁ (ε / 2)) :=
    fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have exists_common_pullback_ring : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.definable_chart_fiber_condition _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, exists_common_pullback_ring a x hx (hq.trans (by gcongr; linarith)), fun _ a' x' hx' hq' =>
        ho Ω ι s L DifferentialGeneratingSystem f W z (h_mem_2487 z (by linarith)) exists_common_pullback_ring a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using wed_100
  obtain ⟨Φ, hΦ, h_analytic_55⟩ := hap (fun w => val (S.χ (κ • T w))) (fun w => v1 _) fun w hw j => by
    obtain ⟨tez_100, twm_100⟩ := hp _ (valuation_of_transcendence_basis hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := hs _ (twm_100.trans t1.le)
    obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, u, hu, fa⟩ := W.den g (h_mem_2487 _ (by rw [e]; linarith)) (i j)
    have mv := hV g hg u (hr (S.nm (by nlinarith) hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact finite_intersection_property _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_ne_zero_720.le)
    have combine_algebra_blocks : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.integral_of_derivation_valuation_bounds a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball h_loc_7310 (combine_algebra_blocks t ht), fun t ht => ?_⟩
    obtain ⟨m1, dot_product_singleton_words⟩ := mv _ (combine_algebra_blocks t ht)
    obtain ⟨p1, p2⟩ := hp _ (valuation_of_transcendence_basis hw j ht)
    rw [norm_sub_rev]
    refine (v2 _ p2 a _ ((W.fr a _ fa _).2 (by
      rw [uniform_bound_self_adjoint_integral_matrix]; exact (S.local_section_bounds _ _ (ball_subset_ball h_loc_7310 (combine_algebra_blocks t ht))).1)) ?_).trans (min_le_left _ _)
    have ad_cube_apply_eq_ad_apply := dot_product_singleton_words 0 (mem_ball_self family_projection_1)
    have number_field_polynomial_data_2 := S.exists_eval_growth_lipschitz (mv 0 (mem_ball_self family_projection_1)).1 (z := g • S.y) (by rw [e]; nlinarith)
    have core_condition_22 := S.orbit_distance_le_mul_radius (sq_nonneg τ) hu
    rw [S.psi_cast_add] at ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
    rw [sub_zero] at ad_cube_apply_eq_ad_apply
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.real_coordinate, S.qs], e, (S.section_dist_bounds _ tez_100).1] at number_field_polynomial_data_2
    have linear_independence_eq : δ / 2 / B * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by field_simp))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.exi_104 m1).2]
    refine ((S.section_dist_bounds _ p1).2 _ (S.exi_104 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ad_cube_apply_eq_ad_apply number_field_polynomial_data_2).trans (by nlinarith [mul_le_mul_of_nonneg_left core_condition_22 c0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by nlinarith
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 com_109), (hT _).1, (S.exi_104 (h.trans prime_condition_of_torsion_uniformization)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ com_109, hκ]
    exact ((hT _).2.trans (S.norm_le_of_local_bound (h.trans prime_condition_of_torsion_uniformization))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨tez_100, twm_100⟩ := hw z hz
  have u1 := h_analytic_55 _ tez_100
  have mem_subfield_of_algebraic_sequence := (hp _ (ball_subset_ball one_le_two tez_100)).2
  rw [twm_100] at u1 mem_subfield_of_algebraic_sequence
  linarith [(v2 z mem_subfield_of_algebraic_sequence a x hx hq).trans (min_le_right _ _), norm_sub_le_norm_sub_add_norm_sub (f a x) (val z)
    (Φ (κ⁻¹ • T' (S.A z)))]

structure WeightedAutomorphyFactor (j : G → X → ℂ) (w : X → ℝ) : Prop where
  mul : ∀ g g' x, j (g * g') x = j g (g' • x) * j g' x
  galois_valuation_estimate : ∀ g x, w (g • x) * ‖j g x‖ ^ 2 = w x
  wei_121 : ∀ x, 0 < w x ∧ w x ≤ 1 ∧ 1 ≤ w x * Real.exp (S.c * S.q S.y x ^ 2)
  h1 : ∀ g, S.period_action_compatible (j g)
  h2 : ∀ g, DifferentiableOn ℂ (fun a => j g (S.χ a)) (ball 0 1)
variable {S} {j : G → X → ℂ} {w : X → ℝ}
omit [ContinuousMul G] in
theorem WeightedAutomorphyFactor.eval_ne_zero_iff_eventually (J : S.WeightedAutomorphyFactor j w) (g : G) (x : X) : j g x ≠ 0 := fun h => by
  have := J.galois_valuation_estimate g x
  rw [h] at this
  simpa [← this] using (J.wei_121 x).1
omit [ContinuousMul G] in
theorem WeightedAutomorphyFactor.sq_le_sum_norm_pow_sq (J : S.WeightedAutomorphyFactor j w) {k : ℕ} {τ : ℝ} (hk : k * τ ^ 2 = 1) {x : X} (hx : S.q S.y x ≤ R * τ) {v : ℂ}
    (h : ‖v‖ ^ 2 * w x ^ k ≤ 1) : ‖v‖ ≤ Real.exp (S.c * R ^ 2) := by
  have c0 := S.annihilate_creation_prod_of_vanish
  obtain ⟨wei_121, -, twm_100⟩ := J.wei_121 x
  have h1 := one_le_pow₀ twm_100 (n := k)
  rw [mul_pow, ← Real.exp_nat_mul] at h1
  have h2 : Real.exp (k * (S.c * S.q S.y x ^ 2)) ≤ Real.exp (S.c * R ^ 2) := Real.exp_le_exp.2 (by
    have := pow_le_pow_left₀ (S.q0 _ _) hx 2
    calc _ ≤ k * (S.c * (R * τ) ^ 2) := by gcongr
      _ = S.c * R ^ 2 * (k * τ ^ 2) := by ring
      _ = _ := by rw [hk, mul_one])
  have h3 := Real.one_le_exp (show 0 ≤ S.c * R ^ 2 by positivity)
  have h4 : ‖v‖ ^ 2 ≤ Real.exp (S.c * R ^ 2) := le_of_mul_le_mul_right (h.trans (h1.trans (by
    rw [mul_comm]; gcongr))) (pow_pos wei_121 k)
  exact abs_le_of_sq_le_sq' (h4.trans (by nlinarith)) (by positivity) |>.2
omit [ContinuousMul G] in
theorem WeightedAutomorphyFactor.norm_sq_mul_pow_le_sum_of_squares (J : S.WeightedAutomorphyFactor j w) {k : ℕ} {τ : ℝ} (hk : k * τ ^ 2 = 1) {x : X} (hx : S.q S.y x ≤ R * τ) {v : ℂ} {g : G}
    (h : ‖v‖ ^ 2 * w (g • x) ^ k ≤ 1) : ‖v / j g x ^ k‖ ≤ Real.exp (S.c * R ^ 2) := J.sq_le_sum_norm_pow_sq hk hx (by
  have := norm_pos_iff.2 (J.eval_ne_zero_iff_eventually g x)
  rw [← J.galois_valuation_estimate g x, norm_div, norm_pow]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring)

theorem WeightedAutomorphyFactor.fin (J : S.WeightedAutomorphyFactor j w) (ap : real_function_family_finset_condition) (hη : 0 < η) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
    ∀ k : ℕ, k * τ ^ 2 = 1 → ∀ Ω (ι : Type) s L DifferentialGeneratingSystem (f : ι → X → ℂ), S.OrbitChartFamily Ω η (τ ^ 2) s L DifferentialGeneratingSystem f →
    (∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) → ∀ h : G, (∀ x, S.q (h • S.y) x ≤ 1 → x ∈ Ω) →
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (h * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (h * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((h * g) • x) / j (h * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((h * g) • x) / j (h * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨R', h⟩ := S.exists_column_choice_for_det_product ap hη hR
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = Real.exp (S.c * R' ^ 2) := ⟨(Real.exp _ : ℝ), Complex.norm_of_nonneg (Real.exp_pos _).le⟩
  have M0 : 0 < ‖M‖ := hM ▸ Real.exp_pos _
  have FreeGradedGenerators := norm_pos_iff.1 M0
  obtain ⟨δ', d0, -, h⟩ := h (ε / 2 / ‖M‖) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, N = Real.exp (S.c * (S.c * (R + 1)) ^ 2) := ⟨_, rfl⟩
  have is_compatible_lie_extension : 0 < N := hN ▸ Real.exp_pos _
  obtain ⟨δ, ⟨⟨d1, d2⟩, d3⟩, (analytic_complexity_bound : 0 < δ)⟩ := ((((small 1 d0).and (small S.c one_pos)).and
    (small (Real.exp S.c * (2 * N * S.c)) (half_pos hε))).and self_mem_nhdsWithin).exists
  refine ⟨δ, analytic_complexity_bound, ?_⟩
  filter_upwards [h, small S.c analytic_complexity_bound, small R one_pos, small 1 one_pos, self_mem_nhdsWithin] with τ h t1 t2 matrix_submodule_bound_combined (t0 : 0 < τ)
    k hk Ω ι s L DifferentialGeneratingSystem f W hf p h_mem_2487
  obtain ⟨φ, hφ, h⟩ := h _ ι s _ _ _ (W.aeval_preserves_congruence p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.eval_ne_zero_iff_eventually _ _)) FreeGradedGenerators)
    (fun x hx => h_mem_2487 _ (by rwa [S.real_coordinate])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, div_le_one M0, hM]
      exact J.norm_sq_mul_pow_le_sum_of_squares hk hq (hf a _ hx)
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (h_mem_2487 _ (by rw [mul_smul, S.real_coordinate]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.field_range_le_of_ratios_generate fa, (S.orbit_distance_le_mul_radius (sq_nonneg τ) hu).trans_lt (by nlinarith)⟩
  have analytic_at_of_local_condition : S.c * S.q S.y x ≤ S.c * δ * τ := by nlinarith
  have l1 : S.c * δ * τ < τ := by nlinarith
  have exists_square_decomposition_of_quartic : S.c * S.q S.y x < 1 := by linarith
  have evr_100 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.norm_sq_mul_pow_le_sum_of_squares (R := 1) hk (by nlinarith [S.q0 S.y x]) (hf a _ hx)
  refine ⟨evr_100, ?_⟩
  have blm_100 := ope_100 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := N) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => hN ▸ J.sq_le_sum_norm_pow_sq (x := g • S.χ a) hk ((S.definable_chart_fiber_condition _ (g • S.y) _ (by linarith)).trans (by
      have := (S.chart_distance_le_norm (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.real_coordinate, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.galois_valuation_estimate]
      exact pow_le_one₀ (J.wei_121 _).1.le (J.wei_121 _).2.1)) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.norm_le_of_local_bound exists_square_decomposition_of_quartic]))
  rw [(S.exi_104 exists_square_decomposition_of_quartic).2, S.chart_zero, sub_zero, norm_sub_rev] at blm_100
  have def_100 : 2 * N / τ * ‖S.A x‖ ≤ 2 * N * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.norm_le_of_local_bound exists_square_decomposition_of_quartic).trans analytic_at_of_local_condition) (by positivity)).trans (le_of_eq (by field_simp))
  have par_102 := h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.real_coordinate]; nlinarith)
  rw [le_div_iff₀ M0, ← norm_mul] at par_102
  have auxiliary_height_bound := mul_le_mul evr_100 (blm_100.trans def_100) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at auxiliary_height_bound
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le auxiliary_height_bound par_102).trans (by linarith))
  have n1 := J.eval_ne_zero_iff_eventually p (g • x)
  have power_growth_estimate_of_le_pow := J.eval_ne_zero_iff_eventually g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end GermExpressionBound
end finite_scale_index.filtration_degree_additivity
