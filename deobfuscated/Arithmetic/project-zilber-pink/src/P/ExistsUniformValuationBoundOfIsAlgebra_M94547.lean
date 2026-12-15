import P.PolynomialExpressionBoundMapOfMonomial_M37828

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound
open Metric Set finite_scale_index.filtration_degree_additivity
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : GermExpressionBound G X e d)

structure IteratedIdealBounds (η N : ℝ) : Prop where
  integer_ring_criterion_of_saturation : 4 ≤ S.c
  aeval_tower_eq_eval_map : e ≤ S.c
  hη : 1 ≤ S.c * η
  is_compatible_lie_extension : 0 ≤ N
  one : 1 ∈ S.N 0
  mul : ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → ∀ u ∈ S.N r, ∀ v ∈ S.N s, u * v ∈ S.N (r + 2 * s)
  sec : ∀ s x, 0 ≤ s → s ≤ 1 → S.q S.y x ≤ s ^ 2 → ∃ g ∈ S.N (S.c * s), g • S.y = x
  exists_alg_equiv_of_fixed_values : ∀ r, ∀ u ∈ S.N r, ∀ κ : G, κ • S.y = S.y → κ⁻¹ * u * κ ∈ S.N r
  differential_span_of_derivation_stability : ∀ (v : G → ℂ) ε, (∀ κ p : G, κ • S.y = S.y → p • S.y = S.y → κ⁻¹ * p ∈ S.N (S.c ^ 9)⁻¹ → ‖v p - v κ‖ ≤ ε) →
    ∀ p : G, p • S.y = S.y → ‖v p - v 1‖ ≤ N * ε
  lie_bracket_intertwining : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, S.B 0 (b 0) + S.B 1 (b 1) = a ∧ ∀ i, ‖b i‖ ≤ S.c * ‖a‖
  power_bounds_of_rank_le : ∀ i b, ‖S.B i b‖ ≤ S.c * ‖b‖

theorem exists_uniform_valuation_bound_of_is_algebraic {c x : ℝ} (integer_ring_criterion_of_saturation : 4 ≤ c) (x0 : 0 ≤ x) {i j : ℕ} (h : i < j) : 4 * (c ^ i * x) ≤ c ^ j * x := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right integer_ring_criterion_of_saturation (by positivity)).trans ((pow_succ' c i).ge.trans
    (pow_le_pow_right₀ (by linarith) h))) x0
theorem eventually_analytic_orbit_relation {ρ ε r : ℝ} (h0 : 0 < ρ) (hρ : S.c * S.c * (4 * ρ) ≤ 1) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : S.c * r ≤ ρ) (r2 : S.c * (S.c * r) ≤ ε * ρ)
    {u : G} (hu : u ∈ S.N r) (i : Fin 2) : ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, le_one_sub_inv_mul⟩ := S.local_section_bounds i a (sub ha)
    have iterate_two_pow_le_ack := le_one_sub_inv_mul.trans_lt (mem_ball_zero_iff.1 ha)
    have iterate_ack_le_higher_ack := S.quadratic_forms_eq_sum_embeddings r tendsto_inv_pow_at_top_zero u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.definable_chart_fiber_condition S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      refine lt_of_lt_of_le ?_ hρ
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.exists_eval_growth_lipschitz a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left iterate_ack_le_higher_ack c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := ope_100 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

variable {S} {η N : ℝ} (Q : IteratedIdealBounds S η N)
include Q
theorem IteratedIdealBounds.lie_representation_of_adjoint_generation : ∃ ρ > 0, ρ ≤ 1 ∧ S.c * S.c * (4 * ρ) ≤ 1 ∧ S.c ^ 3 * ρ = 1 := by
  have c0 := S.annihilate_creation_prod_of_vanish
  obtain ⟨ρ, h0, h⟩ : ∃ ρ > 0, S.c ^ 3 * ρ = 1 := ⟨(S.c ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  exact ⟨ρ, h0, by linarith [exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation h0.le (show 0 < 3 by omega)], by linarith [exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation h0.le (show 2 < 3 by omega)], h⟩
theorem IteratedIdealBounds.exists_polynomial_inverse_family {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h_loc_9582 : S.c ^ 8 * r ≤ 1) : ∀ u ∈ S.N r, ∀ v ∈ S.N r, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ S.c ^ 4 * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := fun u mu v mv => by
  have c0 := S.annihilate_creation_prod_of_vanish
  have integer_ring_criterion_of_saturation := Q.integer_ring_criterion_of_saturation
  obtain ⟨ρ, h0, h1, h2, h3⟩ := Q.lie_representation_of_adjoint_generation
  have hr : S.c ^ 5 * r ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have p1 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero (show 1 < 3 by omega)
  have projection_eq_of_bracket_eq_zero := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero (show 3 < 4 by omega)
  have transpose_mul_form_eq_form_mul := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero (show 4 < 5 by omega)
  have p0 := mul_nonneg c0.le tendsto_inv_pow_at_top_zero
  have h := fun u (m : u ∈ S.N r) => eventually_analytic_orbit_relation S (ε := S.c⁻¹ / 4) h0 h2 tendsto_inv_pow_at_top_zero (by linarith) (by
    rw [div_mul_eq_mul_div, le_div_iff₀ four_pos, le_inv_mul_iff₀ c0]; linarith) m
  choose b hb hb' using Q.lie_bracket_intertwining
  obtain ⟨R, hR⟩ : ∃ R : ((S.B 0).coprod (-S.B 1)).NonlinearRightInverse, (R.nnnorm : ℝ) = S.c :=
    ⟨⟨fun a => (b a 0, -b a 1), ⟨S.c, c0.le⟩, fun a => norm_prod_le_iff.2 ⟨hb' a 0, (norm_neg _).trans_le (hb' a 1)⟩,
      fun a => by simpa using hb a⟩, rfl⟩
  have hu := h u mu
  have wed_100 := h v mv
  have hu' := S.orbit_distance_le_mul_radius tendsto_inv_pow_at_top_zero mu
  have hv' := S.orbit_distance_le_mul_radius tendsto_inv_pow_at_top_zero mv
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((wed_100 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; rw [hR]; ring
  have bracket_quadratic_form_le := S.q0 S.y (u • S.y)
  have definable_formula_exists_arrays := S.q0 S.y (v • S.y)
  obtain ⟨s, hs⟩ : ∃ s, s = S.q S.y (u • S.y) + S.q S.y (v • S.y) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * S.c * S.c * s) ⊆ ball 0 ρ := closedBall_subset_ball (by
    linarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * (S.c * r) by linarith) (show 0 ≤ 2 * S.c * S.c by positivity)])
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (wed_100 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.norm_le_of_local_bound a) (S.norm_le_of_local_bound b)).trans (le_of_eq ?_)
    rw [S.psi_cast_add, S.psi_cast_add, hs]; push_cast; rw [hR]; field_simp; ring)
  obtain ⟨p1', p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, le_one_sub_inv_mul⟩ := S.local_section_bounds 0 _ (ball_subset_ball h1 p1')
  refine ⟨_, a1, _, (S.local_section_bounds 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.exi_104 (hu 0 _ p1').1).2, ← (S.exi_104 (wed_100 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.definable_chart_fiber_condition _ (u • S.y) _ (by linarith)).trans ?_
    rw [S.real_coordinate, ← hs, pow_succ', mul_assoc]
    have := le_one_sub_inv_mul.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith [exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0 (show 0 < 2 by omega), exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0 (show 2 < 3 by omega)]) c0.le

variable {Ω : Set X} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {DifferentialGeneratingSystem : ι → G → Prop} {f : ι → X → ℂ}
theorem IteratedIdealBounds.exi_103 {r ρ ε : ℝ} (h0 : 0 ≤ r) (h1 : S.c * r ≤ ρ) (h2 : S.c ^ 20 * ρ ≤ 1) (W : S.OrbitChartFamily Ω η r s L DifferentialGeneratingSystem f) (hy : S.y ∈ Ω) (e0 : 0 ≤ ε)
    (ho : ∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ S.c ^ 6 * ρ → S.q S.y z ≤ S.c ^ 6 * ρ → ‖f a z - f a x‖ ≤ ε) :
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have integer_ring_criterion_of_saturation := Q.integer_ring_criterion_of_saturation
  have hN := Q.differential_span_of_derivation_stability
  obtain ⟨r₁, tendsto_inv_pow_at_top_zero, r1⟩ : ∃ r₁ > 0, S.c ^ 9 * r₁ = 1 := ⟨(S.c ^ 9)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  rw [inv_eq_of_mul_eq_one_right r1] at hN
  have abv_100 : r ≤ ρ := by nlinarith
  have family_projection_1 := h0.trans abv_100
  have com_109 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero.le (show 0 < 1 by omega)
  have shifted_commutator_sandwich_eq_zero := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero.le (show 1 < 8 by omega)
  have mul_106 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation tendsto_inv_pow_at_top_zero.le (show 8 < 9 by omega)
  have analytic_at_of_local_condition := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation family_projection_1 (show 0 < 4 by omega)
  have l1 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation family_projection_1 (show 4 < 5 by omega)
  have exists_square_decomposition_of_quartic := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation family_projection_1 (show 5 < 6 by omega)
  have exi_119 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation family_projection_1 (show 6 < 9 by omega)
  have exists_affine_fourth_power_repr := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation family_projection_1 (show 9 < 20 by omega)
  have hT := Q.exists_polynomial_inverse_family (r := r₁ + 2 * r₁) (by positivity) (by linarith)
  have hη : r₁ + 2 * r₁ ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h5 : 2 * (S.c ^ 4 * ρ) ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h3 : ρ ≤ r₁ := le_of_mul_le_mul_left (show S.c ^ 9 * _ ≤ S.c ^ 9 * _ by linarith) (by positivity)
  have half_support_integral : ∀ κ : G, κ⁻¹ * κ ∈ S.N r₁ := fun κ => (inv_mul_cancel κ).symm ▸ S.nm tendsto_inv_pow_at_top_zero.le Q.one
  have hV := Q.mul r₁ r₁ tendsto_inv_pow_at_top_zero.le (by linarith) tendsto_inv_pow_at_top_zero.le
  have h7 : ρ ≤ S.c ^ 6 * ρ := by linarith
  have h_loc_7006 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.real_coordinate κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ S.N (r₁ + 2 * r₁) ∧ DifferentialGeneratingSystem a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨a1, a3, le_one_sub_inv_mul⟩ ⟨evr_100, def_100, par_102⟩ uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ evr_100
    simp only [mul_smul, smul_left_cancel_iff, h_loc_7006 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (add_le_add le_one_sub_inv_mul par_102) (by positivity))
    obtain ⟨w, ⟨tez_100, twm_100⟩, analytic_tensor_entry, invariant_period_coefficient⟩ := W.finite_condition_of_valuation κ (hκ.symm ▸ hy) a b uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant _ (S.nm hη a1) _ (S.nm hη evr_100) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (uniform_bound_self_adjoint_integral_matrix ▸ hx), e ▸ (W.fr b g' def_100 z).2 (exists_subst_hom_preserving_constant ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_le_6298 : S.q S.y w ≤ S.c ^ 6 * ρ := (S.definable_chart_fiber_condition _ (g • x) _ (by linarith)).trans (by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w tez_100 _ (W.field_range_le_of_ratios_generate a3) h_le_6298 (le_one_sub_inv_mul.trans h7)
    have mem_subfield_of_algebraic_sequence := ho b _ (W.field_range_le_of_ratios_generate def_100) w twm_100 (par_102.trans h7) h_le_6298
    rw [← invariant_period_coefficient] at mem_subfield_of_algebraic_sequence
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ S.N r₁ → P κ a g := fun p hp i => by
    obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, uniform_bound_self_adjoint_integral_matrix, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (S.nm (abv_100.trans h3) hu), fa, by
      rw [mul_smul, h_loc_7006 p hp]; exact (S.orbit_distance_le_mul_radius h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with uniform_bound_self_adjoint_integral_matrix | uniform_bound_self_adjoint_integral_matrix <;> rcases two (s b) with exists_subst_hom_preserving_constant | exists_subst_hom_preserving_constant
    · obtain ⟨o, u, subgroup_image_eq_orbit, h⟩ := H0 κ hκ 1
      have h := h κ (half_support_integral κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h uniform_bound_self_adjoint_integral_matrix subgroup_image_eq_orbit,
        H1 κ hκ _ _ _ _ hb h exists_subst_hom_preserving_constant subgroup_image_eq_orbit, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb uniform_bound_self_adjoint_integral_matrix exists_subst_hom_preserving_constant]
    · linarith [H1 κ hκ _ _ _ _ hb ha exists_subst_hom_preserving_constant uniform_bound_self_adjoint_integral_matrix, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, subgroup_image_eq_orbit, h⟩ := H0 κ hκ 0
      have h := h κ (half_support_integral κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha subgroup_image_eq_orbit uniform_bound_self_adjoint_integral_matrix,
        H1 κ hκ _ _ _ _ h hb subgroup_image_eq_orbit exists_subst_hom_preserving_constant, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  have : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have binary_cubic_covariant : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨g', m, e⟩ := Q.sec (r₁ / S.c) _ (by positivity) ((div_le_one c0).2 (by linarith)) (hq.trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := (S.c ^ 9) ^ 2) ?_ (by positivity)
      rw [← mul_pow, r1]; linarith))
    have hκ : (g'⁻¹ * g) • S.y = S.y := by rw [mul_smul, ← e, inv_smul_smul]
    have h := Q.exists_alg_equiv_of_fixed_values _ _ m _ hκ
    rw [mul_div_cancel₀ _ c0.ne', mul_assoc, mul_inv_cancel_left] at h
    generalize g'⁻¹ * g = κ at h hκ
    have u1 := H2 κ hκ a g _ _ ⟨S.nm (by linarith) h, hg, hq⟩ (hu κ hκ κ (half_support_integral κ))
    have mem_subfield_of_algebraic_sequence := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (fun κ p hκ hp m =>
      H2 κ hκ _ _ _ _ (hu p hp κ m) (hu κ hκ κ (half_support_integral κ))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), binary_cubic_covariant a x hx bracket_quadratic_form_le, binary_cubic_covariant b z hz definable_formula_exists_arrays,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem IteratedIdealBounds.factorial_bound_absorption {δ τ : ℝ} (t0 : 0 < τ) (s1 : S.c ^ 9 * δ < 1) (t1 : S.c * τ ≤ δ) (t2 : S.c ^ 20 * τ ≤ 1)
    (W : S.OrbitChartFamily Ω η (τ ^ 2) s L DifferentialGeneratingSystem f) : ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) :=
    fun p hp hb a b x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays => by
  have c0 := S.annihilate_creation_prod_of_vanish
  have integer_ring_criterion_of_saturation := Q.integer_ring_criterion_of_saturation
  have d0 := (mul_pos c0 t0).trans_le t1
  have matrix_submodule_bound_combined := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation t0.le (show 0 < 20 by omega)
  have d1 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation d0.le (show 0 < 6 by omega)
  have d2 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation d0.le (show 6 < 9 by omega)
  have d3 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation (mul_pos d0 t0).le (show 8 < 9 by omega)
  have analytic_complexity_bound : 0 ≤ S.c ^ 8 * (δ * τ) := by positivity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : S.c ^ 6 * (δ * τ) ≤ τ := by rw [← mul_assoc]; exact mul_le_of_le_one_left t0.le (by linarith)
  have := Q.exi_103 (ρ := δ * τ) (ε := 2 * (S.c ^ 9 * δ)) (sq_nonneg τ) (by nlinarith) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    t0.le (by linarith)) (by positivity)).trans t2) (W.aeval_preserves_congruence g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz bracket_quadratic_form_le definable_formula_exists_arrays => by
      simp only [Pi.one_apply, mul_one]
      refine W.conjugate_projector_intertwining hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.definable_chart_fiber_condition _ (g • x) _ (by rw [S.real_coordinate]; linarith)).trans ?_)) ?_
      · rw [S.real_coordinate]; nlinarith
      · have := S.definable_chart_fiber_condition x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        rw [S.real_coordinate]
        linarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add bracket_quadratic_form_le definable_formula_exists_arrays) c0.le)) c0.le])
    a b x hx z hz (S.real_coordinate g _ _ ▸ bracket_quadratic_form_le) (S.real_coordinate g _ _ ▸ definable_formula_exists_arrays)
  simpa using this

theorem IteratedIdealBounds.polynomial_expression_bound_map_of_monomials : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)), e * 2 = m ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ S.c ^ 4 * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ S.c ^ 4 ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have c0 := S.annihilate_creation_prod_of_vanish
  choose b hb hb' using Q.lie_bracket_intertwining
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have n : ∀ j, ‖b' j‖ ≤ S.c := fun j => (hb' _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, rfl, fun a => ⟨?_, ?_⟩, fun w => ?_,
    fun j => ⟨(n j).trans (le_self_pow₀ S.c1 four_ne_zero), ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · rw [hT]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul (norm_le_pi_norm w j) ((Q.power_bounds_of_rank_le _ _).trans
      (mul_le_mul_of_nonneg_left (n j) c0.le)) (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    linarith [mul_le_mul_of_nonneg_right Q.aeval_tower_eq_eval_map (show 0 ≤ S.c ^ 2 * ‖w‖ by positivity), exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation (norm_nonneg w) (show 3 < 4 by omega),
      show 0 ≤ S.c ^ 3 * ‖w‖ by positivity]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

omit Q in
def real_function_family_finset_condition : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
variable (ap : real_function_family_finset_condition) {R B σ δ τ : ℝ} (maximal_valuation_difference : 1 ≤ R) (hB : B = S.c * R * (S.c ^ 4 * 2)) (s0 : 0 < σ) (hδ : δ = S.c ^ 8 * σ * B)
  (s1 : S.c ^ 9 * δ < 1) (t0 : 0 < τ) (t1 : B * τ ≤ σ ^ 2) (W : S.OrbitChartFamily Ω η (τ ^ 2) s L DifferentialGeneratingSystem f)
include maximal_valuation_difference hB s0 hδ s1 t0 t1
theorem IteratedIdealBounds.exists_uniform_integral_span_bound : S.c * R ≤ B ∧ 1 ≤ B ∧ R ≤ B ∧ S.c ^ 8 * σ ≤ δ ∧ S.c ^ 17 * σ < 1 ∧ B * τ ≤ σ ∧ τ ≤ B * τ := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have a : R ≤ S.c * R := le_mul_of_one_le_left (by linarith) S.c1
  have b : S.c * R ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ S.c1 (n := 4)])
  have c : S.c ^ 8 * σ ≤ δ := hδ ▸ le_mul_of_one_le_right (by positivity) (by linarith)
  have d : S.c ^ 17 * σ < 1 := by linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ S.c ^ 9 by positivity)]
  exact ⟨b, by linarith, a.trans b, c, d, t1.trans (pow_le_of_le_one s0.le (by linarith [exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation s0.le (show 0 < 17 by omega)])
    two_ne_zero), le_mul_of_one_le_left t0.le (by linarith)⟩
theorem IteratedIdealBounds.exists_small_parameters_satisfying_bounds {ρ : ℝ} (h_loc_7310 : ρ ≤ 1) (h_loc_2488 : S.c ^ 3 * ρ = 1) : (0 < δ ∧ δ ≤ 2 * S.c ∧ B * τ < ρ ∧ σ ≤ 1 ∧ S.c * σ ≤ 1) ∧
    (S.c * σ + 2 * τ ^ 2 ≤ 2 * (S.c * σ) ∧ S.c * (B * τ) < 1 ∧ S.c * R * τ < 1 ∧ S.c ^ 2 * τ ≤ δ / 2) ∧ S.c * τ ≤ δ ∧
    S.c ^ 20 * τ ≤ 1 ∧ S.c * (2 * (S.c * σ)) ≤ ρ ∧ S.c * (S.c * (2 * (S.c * σ))) ≤ S.c ^ 8 * σ / 2 * ρ := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have integer_ring_criterion_of_saturation := Q.integer_ring_criterion_of_saturation
  obtain ⟨a1, a2, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := Q.exists_uniform_integral_span_bound maximal_valuation_difference hB s0 hδ s1 t0 t1
  have com_109 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 0 < 1 by omega)
  have shifted_commutator_sandwich_eq_zero := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 1 < 2 by omega)
  have mul_106 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 2 < 3 by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 3 < 5 by omega)
  have connected_invariant_open_comparison := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 5 < 6 by omega)
  have card_orthogonal_set_le := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 6 < 8 by omega)
  have differential_generating_system_2 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation s0.le (show 8 < 17 by omega)
  have differential_generating_system_seven : S.c ^ 3 * σ ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have d0 : 0 < δ := by linarith
  have d1 := exists_uniform_valuation_bound_of_is_algebraic integer_ring_criterion_of_saturation d0.le (show 0 < 9 by omega)
  have t2 : B * τ < ρ := by linarith
  have matrix_submodule_bound_combined : τ ^ 2 ≤ τ := pow_le_of_le_one t0.le (by linarith) two_ne_zero
  have valuation_of_lie_reduction_1 := mul_le_mul_of_nonneg_left (iterate_ack_le_higher_ack.trans iterate_two_pow_le_ack) (show 0 ≤ S.c ^ 2 by positivity)
  have polynomial_criterion_of_valuation_reduction := mul_le_mul_of_nonneg_left iterate_two_pow_le_ack c0.le
  have prime_condition_of_torsion_uniformization : S.c * R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a1 t0.le]
  have t8 := mul_le_mul_of_nonneg_left (iterate_ack_le_higher_ack.trans t1) (show 0 ≤ S.c ^ 20 by positivity)
  have t9 := mul_le_one₀ le_one_sub_inv_mul.le (show 0 ≤ S.c ^ 3 * σ by positivity) (differential_generating_system_seven.trans h_loc_7310)
  exact ⟨⟨d0, by linarith, t2, by linarith, by linarith⟩, ⟨by linarith, by linarith, prime_condition_of_torsion_uniformization, by linarith⟩,
    by linarith [mul_le_mul_of_nonneg_left iterate_ack_le_higher_ack c0.le], by linarith, by linarith,
    by linarith [congrArg (S.c ^ 5 * σ * ·) h_loc_2488]⟩
include ap W
theorem IteratedIdealBounds.exists_column_choice_for_det_product (h_mem_2487 : ∀ x, S.q S.y x ≤ 1 → x ∈ Ω) (hf : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ S.c * (B + 2 * S.c) * τ → ‖f a x‖ ≤ 1) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ →
      ‖f a x - φ (S.A z)‖ ≤ (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have integer_ring_criterion_of_saturation := Q.integer_ring_criterion_of_saturation
  have is_compatible_lie_extension := Q.is_compatible_lie_extension
  obtain ⟨m, i, b, T, T', hm, hT, coordinate_not_mem, hb⟩ := Q.polynomial_expression_bound_map_of_monomials
  obtain ⟨ρ, family_projection_1, h_loc_7310, rho_eq_of_mem_level_two, h_loc_2488⟩ := Q.lie_representation_of_adjoint_generation
  obtain ⟨⟨d0, d1, t2, a1, a2⟩, ⟨a3, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, valuation_of_lie_reduction_1⟩, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := Q.exists_small_parameters_satisfying_bounds maximal_valuation_difference hB s0 hδ s1 t0 t1 h_loc_7310 h_loc_2488
  have ho := Q.factorial_bound_absorption t0 s1 le_one_sub_inv_mul iterate_two_pow_le_ack W
  rw [hm]
  have nonzero_separator_spec : 0 < (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) := by positivity
  generalize (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) = ω at ho nonzero_separator_spec
  have hV := fun u (m : u ∈ S.N (2 * (S.c * σ))) => eventually_analytic_orbit_relation S family_projection_1 rho_eq_of_mem_level_two (by positivity) iterate_ack_le_higher_ack a7 m
  have h_ne_zero_720 : 0 ≤ S.c ^ 4 := by positivity
  clear le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 rho_eq_of_mem_level_two h_loc_2488 s1
  generalize S.c ^ 4 = β at hB coordinate_not_mem hb h_ne_zero_720
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have h_loc_20332 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have finite_intersection_property : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h h_loc_20332.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ finite_intersection_property _ ((coordinate_not_mem w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.chart_distance_le_norm h).trans n⟩
  have wed_100 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ ω) := fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have exists_common_pullback_ring : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.definable_chart_fiber_condition _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, exists_common_pullback_ring a x hx (hq.trans (mul_le_mul_of_nonneg_right d1 t0.le)), fun _ a' x' hx' hq' =>
        ho z (h_mem_2487 z (by linarith)) exists_common_pullback_ring a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using wed_100
  obtain ⟨Φ, hΦ, h_analytic_55⟩ := ap _ ω (fun w => val (S.χ (κ • T w))) (fun w => v1 _) (fun w hw j => by
    obtain ⟨tez_100, twm_100⟩ := hp _ (valuation_of_transcendence_basis hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := Q.sec σ _ s0.le a1 (twm_100.trans t1)
    obtain ⟨a, uniform_bound_self_adjoint_integral_matrix, u, hu, fa⟩ := W.den g (h_mem_2487 _ (by rw [e]; linarith)) (i j)
    have mv := hV _ (S.nm a3 (Q.mul _ _ (by positivity) a2 (sq_nonneg τ) g hg u hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact finite_intersection_property _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_ne_zero_720)
    have combine_algebra_blocks : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.integral_of_derivation_valuation_bounds a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball h_loc_7310 (combine_algebra_blocks t ht), fun t ht => ?_⟩
    obtain ⟨m1, dot_product_singleton_words⟩ := mv _ (combine_algebra_blocks t ht)
    obtain ⟨p1, p2⟩ := hp _ (valuation_of_transcendence_basis hw j ht)
    rw [norm_sub_rev]
    refine v2 _ p2 a _ ((W.fr a _ fa _).2 (by rw [uniform_bound_self_adjoint_integral_matrix]; exact (S.local_section_bounds _ _ (ball_subset_ball h_loc_7310 (combine_algebra_blocks t ht))).1)) ?_
    have ad_cube_apply_eq_ad_apply := dot_product_singleton_words 0 (mem_ball_self family_projection_1)
    have number_field_polynomial_data_2 := S.exists_eval_growth_lipschitz (mv 0 (mem_ball_self family_projection_1)).1 (z := g • S.y) (by rw [e]; linarith [mul_le_mul_of_nonneg_left twm_100 c0.le])
    have core_condition_22 := S.orbit_distance_le_mul_radius (sq_nonneg τ) hu
    rw [S.psi_cast_add] at ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
    rw [sub_zero] at ad_cube_apply_eq_ad_apply
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.real_coordinate, S.qs], e, (S.section_dist_bounds _ tez_100).1] at number_field_polynomial_data_2
    have linear_independence_eq : S.c ^ 8 * σ / 2 * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by rw [hδ]; ring))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.exi_104 m1).2]
    refine ((S.section_dist_bounds _ p1).2 _ (S.exi_104 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ad_cube_apply_eq_ad_apply number_field_polynomial_data_2).trans (by
      linarith [mul_le_mul_of_nonneg_left core_condition_22 c0.le, mul_le_mul_of_nonneg_right valuation_of_lie_reduction_1 t0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel) nonzero_separator_spec
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by linarith [mul_lt_mul_of_pos_left hz c0]
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 h_loc_20332), (hT _).1, (S.exi_104 (h.trans prime_condition_of_torsion_uniformization)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ h_loc_20332, hκ]
    exact ((hT _).2.trans (S.norm_le_of_local_bound (h.trans prime_condition_of_torsion_uniformization))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨tez_100, twm_100⟩ := hw z hz
  have u1 := h_analytic_55 _ tez_100
  have mem_subfield_of_algebraic_sequence := (hp _ (ball_subset_ball one_le_two tez_100)).2
  rw [twm_100] at u1 mem_subfield_of_algebraic_sequence
  linarith [v2 z mem_subfield_of_algebraic_sequence a x hx hq, norm_sub_le_norm_sub_add_norm_sub (f a x) (val z) (Φ (κ⁻¹ • T' (S.A z)))]

theorem IteratedIdealBounds.fin {j : G → X → ℂ} {w : X → ℝ} (J : S.WeightedAutomorphyFactor j w) {V ε : ℝ} (hV : Real.exp (S.c * (S.c * (B + 2 * S.c)) ^ 2) ≤ V)
    (hε : Real.exp S.c * (2 * V * S.c * δ) + (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) * V ≤ ε) {k : ℕ}
    (hk : k * τ ^ 2 = 1) (hf : ∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) (p : G) (h_mem_2487 : ∀ x, S.q (p • S.y) x ≤ 1 → x ∈ Ω) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (p * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (p * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((p * g) • x) / j (p * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.annihilate_creation_prod_of_vanish
  have c1 := S.c1
  obtain ⟨-, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := Q.exists_uniform_integral_span_bound maximal_valuation_difference hB s0 hδ s1 t0 t1
  have com_109 := exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation s0.le (show 0 < 1 by omega)
  have shifted_commutator_sandwich_eq_zero := exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation s0.le (show 1 < 8 by omega)
  have differential_generating_system_2 := exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation s0.le (show 8 < 17 by omega)
  have analytic_complexity_bound : 0 < δ := by linarith
  have d2 : S.c * δ < 1 := by linarith [exists_uniform_valuation_bound_of_is_algebraic Q.integer_ring_criterion_of_saturation analytic_complexity_bound.le (show 1 < 9 by omega), mul_pos c0 analytic_complexity_bound]
  have h_loc_9356 : S.c * τ < δ := by linarith [mul_le_mul_of_nonneg_left (iterate_ack_le_higher_ack.trans iterate_two_pow_le_ack) c0.le]
  have t2 : R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a2 t0.le]
  have matrix_submodule_bound_combined : τ < 1 := by linarith
  have vanish_of_mul_vec_eq_zero := (Real.exp_pos _).trans_le hV
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = V := ⟨V, Complex.norm_of_nonneg vanish_of_mul_vec_eq_zero.le⟩
  have FreeGradedGenerators := norm_pos_iff.1 (hM ▸ vanish_of_mul_vec_eq_zero)
  obtain ⟨φ, hφ, h⟩ := Q.exists_column_choice_for_det_product ap maximal_valuation_difference hB s0 hδ s1 t0 t1 (W.aeval_preserves_congruence p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.eval_ne_zero_iff_eventually _ _)) FreeGradedGenerators)
    (fun x hx => h_mem_2487 _ (by rwa [S.real_coordinate])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, hM, div_le_one vanish_of_mul_vec_eq_zero]
      exact (J.norm_sq_mul_pow_le_sum_of_squares hk hq (hf a _ hx)).trans hV
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (h_mem_2487 _ (by rw [mul_smul, S.real_coordinate]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.field_range_le_of_ratios_generate fa, (S.orbit_distance_le_mul_radius (sq_nonneg τ) hu).trans_lt (by
      linarith [mul_lt_mul_of_pos_right h_loc_9356 t0])⟩
  have analytic_at_of_local_condition : S.c * S.q S.y x ≤ S.c * δ * τ := by linarith [mul_lt_mul_of_pos_left hq c0]
  have l1 : S.c * δ * τ < τ := mul_lt_of_lt_one_left t0 d2
  have exists_square_decomposition_of_quartic : S.c * S.q S.y x < 1 := by linarith
  have evr_100 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.norm_sq_mul_pow_le_sum_of_squares (R := 1) hk (by linarith [le_mul_of_one_le_left (S.q0 S.y x) c1]) (hf a _ hx)
  refine ⟨evr_100, ?_⟩
  have blm_100 := ope_100 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := V) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => (J.sq_le_sum_norm_pow_sq (x := g • S.χ a) (R := S.c * (B + 2 * S.c)) hk ((S.definable_chart_fiber_condition _ (g • S.y) _ (by linarith)).trans (by
      have := (S.chart_distance_le_norm (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.real_coordinate, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right a2 t0.le, le_mul_of_one_le_left t0.le c1]) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.galois_valuation_estimate]
      exact pow_le_one₀ (J.wei_121 _).1.le (J.wei_121 _).2.1)).trans hV) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.norm_le_of_local_bound exists_square_decomposition_of_quartic]))
  rw [(S.exi_104 exists_square_decomposition_of_quartic).2, S.chart_zero, sub_zero, norm_sub_rev] at blm_100
  have def_100 : 2 * V / τ * ‖S.A x‖ ≤ 2 * V * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.norm_le_of_local_bound exists_square_decomposition_of_quartic).trans analytic_at_of_local_condition) (by positivity)).trans (le_of_eq (by field_simp))
  have par_102 := mul_le_mul_of_nonneg_right (h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.real_coordinate]; exact hq.le)) (norm_nonneg M)
  rw [← norm_mul, hM] at par_102
  have auxiliary_height_bound := mul_le_mul evr_100 (blm_100.trans def_100) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at auxiliary_height_bound
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le auxiliary_height_bound par_102).trans hε)
  have n1 := J.eval_ne_zero_iff_eventually p (g • x)
  have power_growth_estimate_of_le_pow := J.eval_ne_zero_iff_eventually g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end PolynomialMethods.weighted_residue_bound
