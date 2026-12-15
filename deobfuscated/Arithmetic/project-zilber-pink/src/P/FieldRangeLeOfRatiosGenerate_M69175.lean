import P.ExistsAnalyticInverseAdd_M29523

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Metric Filter Topology Set

theorem small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a * τ < b :=
  ((continuous_const_mul a).continuousAt.eventually_lt continuousAt_const (by simpa using hb)).filter_mono nhdsWithin_le_nhds

namespace GermExpressionBound
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : GermExpressionBound G X e d)

def period_action_compatible (f : X → ℂ) : Prop := ∀ (g : G) i, DifferentiableOn ℂ (fun a => f (g • S.ψ i a)) (ball 0 1)
structure OrbitChartFamily (Ω : Set X) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (L : ι → Set X) (DifferentialGeneratingSystem : ι → G → Prop) (f : ι → X → ℂ) : Prop where
  fr : ∀ a h, DifferentialGeneratingSystem a h → ∀ x, h • x ∈ L a ↔ x ∈ S.Λ (s a)
  cls : ∀ a, ∀ x ∈ L a, ∃ h, h • S.y = x ∧ DifferentialGeneratingSystem a h
  den : ∀ h : G, h • S.y ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ u ∈ S.N r, DifferentialGeneratingSystem a (h * u)
  finite_condition_of_valuation : ∀ h : G, h • S.y ∈ Ω → ∀ a b, s a = 0 → s b = 1 → ∀ u ∈ S.N η, ∀ v ∈ S.N η, DifferentialGeneratingSystem a (h * u) → DifferentialGeneratingSystem b (h * v) →
    ∀ x ∈ L a ∩ L b, S.q (h • S.y) x ≤ η → ∃ x' ∈ L a ∩ L b, S.q x x' ≤ r ∧ f a x' = f b x'
  integral_of_derivation_valuation_bounds : ∀ a, S.period_action_compatible (f a)

section
variable {S} {Ω : Set X} {η r : ℝ} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {DifferentialGeneratingSystem : ι → G → Prop} {f : ι → X → ℂ}
theorem period_action_compatible.aeval_preserves_congruence {f : X → ℂ} (hf : S.period_action_compatible f) (h : G) : S.period_action_compatible fun x => f (h • x) := fun g i => by
  simpa only [mul_smul] using hf (h * g) i
theorem OrbitChartFamily.aeval_preserves_congruence (W : S.OrbitChartFamily Ω η r s L DifferentialGeneratingSystem f) (h : G) {m : X → ℂ} (hm : S.period_action_compatible m) : S.OrbitChartFamily {x | h • x ∈ Ω} η r s
    (fun a => {x | h • x ∈ L a}) (fun a g => DifferentialGeneratingSystem a (h * g)) fun a x => f a (h • x) * m x where
  fr a g hg x := by rw [← W.fr a _ hg, mul_smul]; rfl
  cls a x hx := by
    obtain ⟨g, e, hg⟩ := W.cls a _ hx
    exact ⟨h⁻¹ * g, by rw [mul_smul, e, inv_smul_smul], by rwa [mul_inv_cancel_left]⟩
  den g hg i := by simpa only [mul_assoc] using W.den (h * g) (by rwa [mul_smul]) i
  finite_condition_of_valuation g hg a b ha hb u hu v wed_100 fa fb x hx hq := by
    obtain ⟨z, hz, h1, h2⟩ := W.finite_condition_of_valuation (h * g) (by rwa [mul_smul]) a b ha hb u hu v wed_100 (by rwa [mul_assoc]) (by rwa [mul_assoc])
      (h • x) hx (by rwa [mul_smul, S.real_coordinate])
    obtain ⟨z, rfl⟩ : ∃ z', z = h • z' := ⟨h⁻¹ • z, by simp⟩
    exact ⟨z, hz, by rwa [S.real_coordinate] at h1, by rw [h2]⟩
  integral_of_derivation_valuation_bounds a g i := (((W.integral_of_derivation_valuation_bounds a).aeval_preserves_congruence h) g i).mul (hm g i)
theorem OrbitChartFamily.field_range_le_of_ratios_generate (W : S.OrbitChartFamily Ω η r s L DifferentialGeneratingSystem f) {a : ι} {g : G} (h : DifferentialGeneratingSystem a g) : g • S.y ∈ L a := (W.fr a g h _).2 (S.base_point_mem_lattice _)
theorem OrbitChartFamily.conjugate_projector_intertwining (W : S.OrbitChartFamily Ω η r s L DifferentialGeneratingSystem f) {a : ι} {x z : X} {τ σ : ℝ} (hx : x ∈ L a) (hz : z ∈ L a) (t0 : 0 < τ) (t1 : τ ≤ 1)
    (s1 : σ < 1) (hb : ∀ w ∈ L a, S.q x w ≤ τ → ‖f a w‖ ≤ 1) (h : S.c * S.q x z ≤ σ * τ) : ‖f a z - f a x‖ ≤ 2 * σ := by
  obtain ⟨g, rfl, hg⟩ := W.cls a x hx
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  rw [S.real_coordinate] at h
  have l : σ * τ < τ := by nlinarith
  obtain ⟨b, hb', rfl⟩ := S.mem_slice_image_of_lt _ z ((W.fr a g hg z).1 hz) (by linarith)
  have n := (S.local_section_bounds _ b hb').2.2.1.trans h
  have := ope_100 ((W.integral_of_derivation_valuation_bounds a g (s a)).mono (ball_subset_ball t1)) (M := 1) (z := b) (fun p hp => by
    obtain ⟨p1, -, -, transpose_mul_form_eq_form_mul⟩ := S.local_section_bounds _ p (ball_subset_ball t1 hp)
    exact hb _ ((W.fr a g hg _).2 p1) (by rw [S.real_coordinate]; exact transpose_mul_form_eq_form_mul.trans (mem_ball_zero_iff.1 hp).le))
    (mem_ball_zero_iff.2 (n.trans_lt l))
  rw [S.psi_cast_add, sub_zero] at this
  refine this.trans ((mul_le_mul_of_nonneg_left n (by positivity)).trans (le_of_eq ?_))
  field_simp
end

variable [ContinuousMul G] {η : ℝ}
omit S in
theorem split {O : Set G} (h : O ∈ 𝓝 1) : ∃ V, IsOpen V ∧ 1 ∈ V ∧ ∀ v ∈ V, ∀ w ∈ V, v * w ∈ O :=
  let ⟨V, h1, h2⟩ := exists_nhds_one_split h
  ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 h1, fun v a w b => h2 v (interior_subset a) w (interior_subset b)⟩

theorem exi_103 (hη : 0 < η) : ∃ C ≥ 1, ∃ N ≥ 0, ∃ ρ₀ > 0, ∀ r ρ : ℝ, 0 ≤ r → S.c * r ≤ ρ → ρ ≤ ρ₀ →
    ∀ Ω (ι : Type) s L DifferentialGeneratingSystem (f : ι → X → ℂ) (ε : ℝ), S.OrbitChartFamily Ω η r s L DifferentialGeneratingSystem f → S.y ∈ Ω → 0 ≤ ε →
    (∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ C * ρ → S.q S.y z ≤ C * ρ → ‖f a z - f a x‖ ≤ ε) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ N * ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨T, adjoint_relation_of_local_coordinates, O, hO, hT⟩ := S.exists_polynomial_inverse_family
  obtain ⟨V, tuple_valuation_approximation_condition, half_support_integral, hV⟩ := split (inter_mem hO (S.nb.mem_of_mem hη))
  obtain ⟨r₀, tendsto_inv_pow_at_top_zero, hr⟩ := S.nb.mem_iff.1 (tuple_valuation_approximation_condition.mem_nhds half_support_integral)
  have op : ∀ κ : G, IsOpen {g | κ⁻¹ * g ∈ V} := fun κ => tuple_valuation_approximation_condition.preimage (continuous_const_mul _)
  obtain ⟨δ, δ0, hδ⟩ := S.valuation_bound_of_derivation_stability (isOpen_biUnion fun κ (_ : κ • S.y = S.y) => op κ) fun g hg =>
    mem_biUnion (s := {κ : G | κ • S.y = S.y}) hg (by simpa using half_support_integral)
  have submodule_size_bound : IsCompact {g : G | g • S.y = S.y} := S.cp.of_isClosed_subset (by
    simpa only [S.integral_matrix_cast_eq] using isClosed_le S.qc (continuous_const (y := 0))) fun g (hg : _ = _) => by simp [hg, S.eventually_bounded_family_relation_of_mem_adjoin]
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := value_direct_sum_ge_log_card submodule_size_bound S.cn (one_smul G S.y) (fun κ => {g | κ⁻¹ * g ∈ V}) fun κ _ =>
    (op κ).mem_nhds (by simpa using half_support_integral)
  have C1 : 1 ≤ S.c * (2 * T + 1) := by nlinarith [mul_pos c0 adjoint_relation_of_local_coordinates]
  refine ⟨_, C1, 8 + 8 * N, by positivity, min δ (min r₀ (min 1 η / (2 * T))), by positivity,
    fun r ρ h0 h1 h2 Ω ι s L DifferentialGeneratingSystem f ε W hy e0 ho => ?_⟩
  rw [le_min_iff, le_min_iff, le_div_iff₀ (by positivity), le_min_iff] at h2
  obtain ⟨h2, h3, h4, h5⟩ := h2
  have abv_100 : r ≤ ρ := by nlinarith
  have h7 : ρ ≤ S.c * (2 * T + 1) * ρ := by nlinarith
  have h_loc_7006 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.real_coordinate κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ O ∩ S.N η ∧ DifferentialGeneratingSystem a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨⟨a1, a2⟩, a3, le_one_sub_inv_mul⟩ ⟨⟨evr_100, blm_100⟩, def_100, par_102⟩ uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ evr_100
    simp only [mul_smul, smul_left_cancel_iff, h_loc_7006 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' : S.q S.y (g • x) ≤ ρ * (2 * T) := by nlinarith
    obtain ⟨w, ⟨tez_100, twm_100⟩, analytic_tensor_entry, invariant_period_coefficient⟩ := W.finite_condition_of_valuation κ (hκ.symm ▸ hy) a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant _ a2 _ blm_100 (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (uniform_bound_self_adjoint_integral_matrix ▸ hx), e ▸ (W.fr b g' def_100 z).2 (exists_subst_hom_preserving_constant ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_le_6298 : S.q S.y w ≤ S.c * (2 * T + 1) * ρ := (S.definable_chart_fiber_condition _ (g • x) _ (by linarith)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w tez_100 _ (W.field_range_le_of_ratios_generate a3) h_le_6298 (le_one_sub_inv_mul.trans h7)
    have mem_subfield_of_algebraic_sequence := ho b _ (W.field_range_le_of_ratios_generate def_100) w twm_100 (par_102.trans h7) h_le_6298
    rw [← invariant_period_coefficient] at mem_subfield_of_algebraic_sequence
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ V → P κ a g := fun p hp i => by
    obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, uniform_bound_self_adjoint_integral_matrix, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (hr (S.nm (abv_100.trans h3) hu)), fa, by
      rw [mul_smul, h_loc_7006 p hp]; exact (S.orbit_distance_le_mul_radius h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with uniform_bound_self_adjoint_integral_matrix | uniform_bound_self_adjoint_integral_matrix <;> rcases two (s b) with exists_subst_hom_preserving_constant | exists_subst_hom_preserving_constant
    · obtain ⟨o, u, subgroup_image_eq_orbit, h⟩ := H0 κ hκ 1
      have h := h κ (by simpa using half_support_integral)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h uniform_bound_self_adjoint_integral_matrix subgroup_image_eq_orbit,
        H1 κ hκ _ _ _ _ hb h exists_subst_hom_preserving_constant subgroup_image_eq_orbit, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant]
    · linarith [H1 κ hκ _ _ _ _ hb ha exists_subst_hom_preserving_constant uniform_bound_self_adjoint_integral_matrix, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, subgroup_image_eq_orbit, h⟩ := H0 κ hκ 0
      have h := h κ (by simpa using half_support_integral)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha subgroup_image_eq_orbit uniform_bound_self_adjoint_integral_matrix,
        H1 κ hκ _ _ _ _ h hb subgroup_image_eq_orbit exists_subst_hom_preserving_constant, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  haveI : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have binary_cubic_covariant : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨κ, hκ, h⟩ := mem_iUnion₂.1 (hδ g (hq.trans h2))
    have u1 := H2 κ hκ a g _ _ ⟨mul_one (κ⁻¹ * g) ▸ hV _ h _ half_support_integral, hg, hq⟩ (hu κ hκ κ (by simpa using half_support_integral))
    have mem_subfield_of_algebraic_sequence := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (by positivity) (fun κ hκ p hp =>
      H2 κ hκ _ _ _ _ (hu p hp.1 κ hp.2) (hu κ hκ κ (by simpa using half_support_integral))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), binary_cubic_covariant a x hx bracket_quadratic_form_le, binary_cubic_covariant b z hz definable_formula_exists_arrays,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem factorial_bound_absorption (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ Ω (ι : Type) s L DifferentialGeneratingSystem (f : ι → X → ℂ),
    S.OrbitChartFamily Ω η (τ ^ 2) s L DifferentialGeneratingSystem f → ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨C, C1, N, is_compatible_lie_extension, ρ₀, family_projection_1, h⟩ := S.exi_103 hη
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ < 1 ∧ N * (2 * σ) ≤ ε := by
    obtain ⟨σ, ⟨a, b⟩, c⟩ := (((small 1 one_pos).and (small (N * 2) hε)).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, by linarith, by linarith⟩
  obtain ⟨δ, ⟨d1, d2⟩, (d0 : 0 < δ)⟩ := (((small C one_pos).and (small (S.c * (S.c * (2 * C))) s0)).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, d0, by nlinarith, ?_⟩
  filter_upwards [small S.c d0, small δ family_projection_1, small 1 one_pos, self_mem_nhdsWithin] with τ t1 t2 matrix_submodule_bound_combined (t0 : 0 < τ) Ω ι s L DifferentialGeneratingSystem f W
    p hp hb a b x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : C * (δ * τ) ≤ τ := by nlinarith
  have := h _ (δ * τ) (sq_nonneg τ) (by nlinarith) t2.le _ _ _ _ _ _ (2 * σ) (W.aeval_preserves_congruence g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays => by
      simp only [Pi.one_apply, mul_one]
      refine W.conjugate_projector_intertwining hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.definable_chart_fiber_condition _ (g • x) _ (by rw [S.real_coordinate]; linarith)).trans ?_)) ?_
      · rw [S.real_coordinate]; nlinarith
      · have := S.definable_chart_fiber_condition x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        have u : S.q x z ≤ S.c * (2 * C) * (δ * τ) := by nlinarith
        rw [S.real_coordinate]
        nlinarith [mul_le_mul_of_nonneg_left u c0.le]) a b x hx z hz (S.real_coordinate g _ _ ▸ bracket_quadratic_form_le) (S.real_coordinate g _ _ ▸ definable_formula_exists_arrays)
  simpa using this.trans s2
end GermExpressionBound
end finite_scale_index.filtration_degree_additivity
