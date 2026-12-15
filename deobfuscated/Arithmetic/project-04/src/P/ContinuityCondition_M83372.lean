import P.ModelLiftingPrinciples_M51216

noncomputable section

open MeasureTheory Metric Set Filter Topology
open w_arith.PolynomialLinearAlgebra_1.Order

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private lemma is_closed_boundary_family {X : Type} (C : BoundaryClosedFlags X 1) : IsClosed (integral_family_over_fraction_field C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma continuous_on_etale_solution_det {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (etale_solution_det w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold etale_solution_det
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma circle_phase_mem_of_boundary {X ι : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.boundary_chart_condition β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ integral_family_over_fraction_field C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : circle_phase_recursion b r θ ∉ integral_family_over_fraction_field C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (circle_phase_recursion b r θ) h
  cases b with
  | none =>
    have hn : ‖circle_phase_recursion none r θ‖ = r⁻¹ := by
      simp [circle_phase_recursion, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - circle_phase_recursion (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have eva_108 : c ≠ circle_phase_recursion (some c) r θ := by
      intro nonvanishing_on_closed_ball_of_frequently
      have h0 : ‖c - circle_phase_recursion (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 nonvanishing_on_closed_ball_of_frequently, norm_zero]
      linarith
    have := h2 c hc eva_108
    rw [hn] at this
    linarith

private lemma circle_map_mem_meromorphic_domain {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ meromorphic_domain e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma cont_diff_meromorphic_factor_circle (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => meromorphic_factor β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [meromorphic_factor, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [meromorphic_factor, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma cont_diff_circle_phase (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (circle_phase_recursion b r) := by
  cases b with
  | none =>
    have : circle_phase_recursion none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma tendsto_root_nhds_gt_zero {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have lie_bracket_eq_zero_of_ne : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr lie_bracket_eq_zero_of_ne.le)).tendsto
    rw [Real.zero_rpow lie_bracket_eq_zero_of_ne.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma finsum_sqrt_mul_le {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
    (hμ : ∀ x ∈ F, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ᶠ x ∈ F, √(μ x) * c ≤ F.ncard * (√(∑ᶠ x ∈ F, μ x) * c) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Set.ncard_eq_toFinset_card F hF]
  have key : ∀ x ∈ hF.toFinset, √(μ x) * c ≤ √(∑ y ∈ hF.toFinset, μ y) * c := by
    intro x hx
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hc
    exact Finset.single_le_sum (fun y hy => hμ y ((Set.Finite.mem_toFinset hF).1 hy)) hx
  calc ∑ x ∈ hF.toFinset, √(μ x) * c ≤ ∑ _x ∈ hF.toFinset, √(∑ y ∈ hF.toFinset, μ y) * c :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finsum_apply {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma interval_integral_mono_nonneg {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem continuity_condition_8 : extension_condition_9 := by
  intro exists_bihomogeneous_coordinates structural_condition_19 real_continuity_condition continuous_integrable_eq X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    h_loc_5964 h_loc_21134 hb
  obtain ⟨ha, hμ, hμ0, hW, -, h_loc_23120⟩ := structural_condition_19 X Z G T C π c w μ a u hC hπ hconn
  have h_exists_69 := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 1 X C hC).2.1
  have exi_115 := Filter.eventually_all.2 fun i =>
    (tendsto_root_nhds_gt_zero (h_loc_5964.2.2.1 i).1).eventually (h_loc_21134 i)
  filter_upwards [exi_115, Ioo_mem_nhdsGT h_loc_5964.1] with r h_arg_5491 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := h_loc_5964.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := circle_map_mem_meromorphic_domain he hr.1 hr.2
    refine continuous_integrable_eq X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (cont_diff_meromorphic_factor_circle b (e i) hρ.ne') ?_ ?_ (h_arg_5491 i)
    · exact hcont.comp_continuous (continuous_circleMap 0 _) hmem
    · intro θ
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · exact (periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹))).comp (σ i)
  have dimension_eq : window_bound_of_iterated_jump (fun t v => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine real_continuity_condition X C k β e σ r₀ r (fun x => ⇑(a x)) b h_loc_5964 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have dimension_eq_1 : window_bound_of_iterated_jump (fun t v => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => meromorphic_factor b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine real_continuity_condition X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b h_loc_5964 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : window_bound_of_iterated_jump (fun t => ⇑(∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x)) b r =
      window_bound_of_iterated_jump (fun t v => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x v) b r := by
    unfold window_bound_of_iterated_jump
    congr 1
    funext θ
    exact finsum_apply (hC.2.2.2 _) a _
  have hB : window_bound_of_iterated_jump (fun t v => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), √(μ x) * ‖v‖) b r ≤
      C.finrank_adjoin_le_card_of_galois_labels * window_bound_of_iterated_jump (fun t v => √(etale_solution_det (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) t) * ‖v‖) b r := by
    have h_cont_42 := continuous_on_etale_solution_det (is_closed_boundary_family C).isOpen_compl hW
    have h_loc_3526 := cont_diff_circle_phase b hr.1.ne'
    have hnot := circle_phase_mem_of_boundary h_loc_5964 hb hr.1 hr.2
    unfold window_bound_of_iterated_jump
    rw [← intervalIntegral.integral_const_mul]
    refine interval_integral_mono_nonneg Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (h_cont_42.comp_continuous h_loc_3526.continuous hnot)).mul
        (h_loc_3526.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(h_loc_23120 _ ht).1, ← h_exists_69 (field_range_le_of_ratios_generate (circle_phase_recursion b r θ)) ht]
      exact finsum_sqrt_mul_le (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, dimension_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← dimension_eq_1]
  exact hB

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
