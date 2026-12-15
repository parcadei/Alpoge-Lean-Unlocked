import P.ModelLiftingPrinciples_M83199
import P.NormSqLeBallIntegral_M18117

open MvPolynomial Matrix Filter Topology MeasureTheory

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.AnalyticDerivative_8

private lemma eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (t : ℂ) (v : Fin 3 → ℂ) : eval (t • v) p = t ^ n * eval v p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = n := by
    by_contra eva_108
    exact (mem_support_iff.mp hd) (hp.coeff_eq_zero (d := d) (fun h' => eva_108 (by rw [← h']; rfl)))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private lemma gradient_smul_of_homogeneous {G : CommonFormallyEtaleHypersurfaceChart ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) (t : ℂ) (w : Fin 3 → ℂ) :
    prime_factors_at_chart G (t • w) = t ^ (δ - 1) • prime_factors_at_chart G w := by
  funext k
  simp [prime_factors_at_chart, eval_smul_of_homogeneous_ternary hG.pderiv]

private lemma prime_factors_at_origin {G : CommonFormallyEtaleHypersurfaceChart ℂ} {δ : ℕ} (hδ : 3 ≤ δ) (hG : G.IsHomogeneous δ) :
    prime_factors_at_chart G (0 : Fin 3 → ℂ) = 0 := by
  have h := gradient_smul_of_homogeneous hG 0 0
  rw [zero_smul, zero_pow (by omega), zero_smul] at h
  exact h

private lemma chart_gradient_norm_lower_bound {G : CommonFormallyEtaleHypersurfaceChart ℂ} {δ : ℕ} (hG : G.IsHomogeneous δ) {m : ℝ}
    (h_loc_14348 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖prime_factors_at_chart G w‖)
    {w : Fin 3 → ℂ} (hw : w ≠ 0) (hwG : eval w G = 0) : ‖w‖ ^ (δ - 1) * m ≤ ‖prime_factors_at_chart G w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set t : ℂ := ((‖w‖ : ℝ) : ℂ)⁻¹ with ht
  have height_comparison_of_auxiliary_hypotheses : ‖t‖ = ‖w‖⁻¹ := by simp [ht]
  have hu : ‖t • w‖ = 1 := by rw [norm_smul, height_comparison_of_auxiliary_hypotheses, inv_mul_cancel₀ hn.ne']
  have huG : eval (t • w) G = 0 := by rw [eval_smul_of_homogeneous_ternary hG, hwG, mul_zero]
  have hg := h_loc_14348 _ hu huG
  rw [gradient_smul_of_homogeneous hG, norm_smul, norm_pow, height_comparison_of_auxiliary_hypotheses] at hg
  calc ‖w‖ ^ (δ - 1) * m ≤ ‖w‖ ^ (δ - 1) * (‖w‖⁻¹ ^ (δ - 1) * ‖prime_factors_at_chart G w‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ‖prime_factors_at_chart G w‖ := by
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma differentiable_at_mvpolynomial_eval {W : ℂ → Fin 3 → ℂ} {s : ℂ} (hW : DifferentiableAt ℂ W s)
    (p : MvPolynomial (Fin 3) ℂ) : DifferentiableAt ℂ (fun t => eval (W t) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (differentiableAt_pi.1 hW i)

private lemma differentiable_cross_product_component {U V : ℂ → Fin 3 → ℂ} {s : ℂ} (hU : DifferentiableAt ℂ U s)
    (hV : DifferentiableAt ℂ V s) (k : Fin 3) : DifferentiableAt ℂ (fun t => (U t ⨯₃ V t) k) s := by
  have hu := differentiableAt_pi.1 hU
  have wed_100 := differentiableAt_pi.1 hV
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
  have symmetric_shear_conjugation := wed_100 0; have g1 := wed_100 1; have g2 := wed_100 2
  fin_cases k <;> simp [cross_apply] <;> fun_prop

private lemma is_connected_punctured_unit_disk : IsConnected {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} := by
  have : {s : ℂ | s ≠ 0 ∧ ‖s‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Set.Ioo 0 1 ×ˢ Set.univ) := by
    ext s
    constructor
    · rintro ⟨hs0, hs1⟩
      exact ⟨(‖s‖, s.arg), ⟨⟨norm_pos_iff.2 hs0, hs1⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I s⟩
    · rintro ⟨p, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Complex.exp_ne_zero, h0.ne']
      · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h1]
  rw [this]
  exact ((isConnected_Ioo (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

private lemma cross_scaled_add (a b : ℂ) (u v : Fin 3 → ℂ) :
    (a • u) ⨯₃ (a • v + b • u) = (a ^ 2) • (u ⨯₃ v) := by
  ext k
  fin_cases k <;> simp [cross_apply] <;> ring

private lemma differentiable_punctured_limit {F : ℂ → ℂ} {S : Set ℂ}
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (C : ℝ)
    (hc : ∀ᶠ t in 𝓝[≠] c, t ∈ S ∧ ‖F t‖ ≤ C) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  have hlim : ∀ t ∈ S, limUnder (𝓝[≠] t) F = F t := fun t ht =>
    ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  set V : Set ℂ := {t | t ≠ c → t ∈ S ∧ ‖F t‖ ≤ C}
  have hV : V ∈ 𝓝 c := by
    rw [eventually_nhdsWithin_iff] at hc
    exact hc
  have hd : DifferentiableOn ℂ F (V \ {c}) := fun t ht =>
    (hF t (ht.1 ht.2).1).differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (V \ {c})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (ht.1 ht.2).2
  have hu := (Complex.differentiableOn_update_limUnder_of_bddAbove hV hd hb).differentiableAt hV
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hV] with t ht
  by_cases htc : t = c
  · subst htc; simp
  · rw [Function.update_of_ne htc, hlim t (ht htc).1]

private lemma differentiable_at_punctured_limit {F : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ t ∈ S, DifferentiableAt ℂ F t) {c : ℂ} (hc : c ∈ S) :
    DifferentiableAt ℂ (fun s => limUnder (𝓝[≠] s) F) c := by
  refine (hF c hc).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds hc] with t ht
  exact ((hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem smooth_form_chart_estimate (δ : ℕ) (hδ : 3 ≤ δ) (G : CommonFormallyEtaleHypersurfaceChart ℂ) (hG : G.IsHomogeneous δ) (h_le_3485 : IsSmoothForm_1 G)
    (m : ℝ) (hm : 0 < m) (h_loc_14348 : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖prime_factors_at_chart G w‖)
    (W : ℂ → Fin 3 → ℂ) (hW : DifferentiableOn ℂ W {s | s ≠ 0 ∧ ‖s‖ < 1})
    (h_loc_13771 : ∀ s, s ≠ 0 → ‖s‖ < 1 → eval (W s) G = 0) (h_loc_8593 : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ W s ≠ 0)
    (i : Fin 3) (σ₀ : ℂ)
    (h_loc_758 : ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ j k, (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) * prime_factors_at_chart G (W s) k =
      (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) * prime_factors_at_chart G (W s) j)
    (j : Fin 3) (hlim : Tendsto (fun s => (W s ⨯₃ deriv W s) j * W s i ^ (δ - 3) / prime_factors_at_chart G (W s) j)
      (𝓝[≠] 0) (𝓝 σ₀))
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | s ≠ 0 ∧ ‖s‖ < 1})
    (log_height_linear_family : ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ h s ≠ 0)
    (hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 → h s ≠ 0 → h t ≠ 0 →
      W s ≠ 0 → W t ≠ 0 → W s ⨯₃ W t = 0 → s = t)
    (h_loc_876 : rank_one_valuation_condition) :
    Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ := by
  classical
  rcases eq_or_ne σ₀ 0 with hσ | hσ
  · simp only [hσ, norm_zero]
    norm_num
  set h_loc_11590 : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ < 1} with h_arg_13638
  have h_loc_6769 : IsOpen h_loc_11590 := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have h_analytic_61 : AnalyticOnNhd ℂ W h_loc_11590 := hW.analyticOnNhd h_loc_6769
  have h_analytic_4 : AnalyticOnNhd ℂ h h_loc_11590 := hh.analyticOnNhd h_loc_6769
  have h_analytic_66 : AnalyticOnNhd ℂ (deriv W) h_loc_11590 := h_analytic_61.deriv
  set P : Fin 3 → ℂ → ℂ := fun k s => (W s ⨯₃ deriv W s) k * W s i ^ (δ - 3) with hP
  set Q : Fin 3 → ℂ → ℂ := fun k s => prime_factors_at_chart G (W s) k with hQ
  set F : ℂ → ℂ := fun s => if hs : ∃ k, Q k s ≠ 0 then P hs.choose s / Q hs.choose s else 0 with h_loc_13165
  have hF : ∀ s ∈ h_loc_11590, ∀ k, Q k s ≠ 0 → F s = P k s / Q k s := by
    intro s hs k hk
    have hex : ∃ k, Q k s ≠ 0 := ⟨k, hk⟩
    simp only [h_loc_13165, hex, ↓reduceDIte]
    have h1 := h_loc_758 s hs.1 hs.2 hex.choose k
    rw [div_eq_div_iff hex.choose_spec hk]
    simpa [hP, hQ] using h1
  have hQW : ∀ s ∈ h_loc_11590, W s ≠ 0 → ∃ k, Q k s ≠ 0 := by
    intro s hs hWs
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h1 := chart_gradient_norm_lower_bound hG h_loc_14348 hWs (h_loc_13771 s hs.1 hs.2)
    have h2 : prime_factors_at_chart G (W s) = 0 := funext hc
    rw [h2, norm_zero] at h1
    have : 0 < ‖W s‖ ^ (δ - 1) * m := by have := norm_pos_iff.2 hWs; positivity
    linarith
  have h_ne_zero_368 : ∀ s k, W s = 0 → Q k s = 0 := by
    intro s k hs
    simp [hQ, hs, prime_factors_at_origin hδ hG]
  have h_ne_zero_24 : ∀ s ∈ h_loc_11590, W s ≠ 0 → ∀ k, P k s = F s * Q k s := by
    intro s hs hWs k
    by_cases hk : Q k s = 0
    · obtain ⟨com_109, matrix_comparison_of_local_data⟩ := hQW s hs hWs
      have h1 := h_loc_758 s hs.1 hs.2 k com_109
      have : P k s * Q com_109 s = 0 := by
        have h_loc_21736 : P k s * Q com_109 s = P com_109 s * Q k s := h1
        rw [h_loc_21736, hk, mul_zero]
      rw [hk, mul_zero]
      exact (mul_eq_zero.1 this).resolve_right matrix_comparison_of_local_data
    · rw [hF s hs k hk, div_mul_cancel₀ _ hk]
  have h_ne_zero_533 : ∀ s ∈ h_loc_11590, W s ≠ 0 →
      ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) / m ^ 2 := by
    intro s hs hWs
    have hn : 0 < ‖W s‖ := norm_pos_iff.2 hWs
    have h_loc_10099 := chart_gradient_norm_lower_bound hG h_loc_14348 hWs (h_loc_13771 s hs.1 hs.2)
    have h_mem_1963 : ‖fun k => P k s‖ ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      simp only [hP, norm_mul, norm_pow]
      exact mul_le_mul (norm_le_pi_norm _ k)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) _) (by positivity) (by positivity)
    have h_loc_22416 : (fun k => P k s) = F s • prime_factors_at_chart G (W s) :=
      funext fun k => by simp [h_ne_zero_24 s hs hWs k, hQ]
    rw [h_loc_22416, norm_smul] at h_mem_1963
    have hpos : 0 < ‖W s‖ ^ (δ - 3) := by positivity
    have key : ‖F s‖ * (‖W s‖ ^ 2 * m) ≤ ‖W s ⨯₃ deriv W s‖ := by
      have h1 : ‖F s‖ * (‖W s‖ ^ (δ - 1) * m) ≤ ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) :=
        (mul_le_mul_of_nonneg_left h_loc_10099 (norm_nonneg _)).trans h_mem_1963
      have he : ‖W s‖ ^ (δ - 1) = ‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) := by
        rw [← pow_add]; congr 1; omega
      rw [he] at h1
      have h2 : ‖F s‖ * (‖W s‖ ^ 2 * m) * ‖W s‖ ^ (δ - 3) ≤
          ‖W s ⨯₃ deriv W s‖ * ‖W s‖ ^ (δ - 3) := by
        calc _ = ‖F s‖ * (‖W s‖ ^ 2 * ‖W s‖ ^ (δ - 3) * m) := by ring
          _ ≤ _ := h1
      exact le_of_mul_le_mul_right h2 hpos
    have hd : 0 < ‖W s‖ ^ 2 * m := by positivity
    have dimension_eq : ‖F s‖ ≤ ‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m) := (le_div_iff₀ hd).2 key
    calc ‖F s‖ ^ 2 ≤ (‖W s ⨯₃ deriv W s‖ / (‖W s‖ ^ 2 * m)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) dimension_eq 2
      _ = _ := by field_simp
  set S : Set ℂ := {s | s ∈ h_loc_11590 ∧ W s ≠ 0} with hS
  have h_loc_7408 : IsOpen S :=
    hW.continuousOn.isOpen_inter_preimage h_loc_6769 (isOpen_compl_singleton (x := (0 : Fin 3 → ℂ)))
  have h_diff_80 : ∀ t ∈ S, DifferentiableAt ℂ F t := by
    intro t ht
    obtain ⟨k, hk⟩ := hQW t ht.1 ht.2
    have h_loc_11380 : DifferentiableAt ℂ W t := (h_analytic_61 t ht.1).differentiableAt
    have h_mem_1480 : DifferentiableAt ℂ (deriv W) t := (h_analytic_66 t ht.1).differentiableAt
    have h_loc_13041 : DifferentiableAt ℂ (P k) t :=
      (differentiable_cross_product_component h_loc_11380 h_mem_1480 k).mul ((differentiableAt_pi.1 h_loc_11380 i).pow _)
    have h_loc_7783 : DifferentiableAt ℂ (Q k) t := by
      simp only [hQ, prime_factors_at_chart]
      exact differentiable_at_mvpolynomial_eval h_loc_11380 _
    refine (h_loc_13041.div h_loc_7783 hk).congr_of_eventuallyEq ?_
    filter_upwards [h_loc_6769.mem_nhds ht.1, h_loc_7783.continuousAt.eventually_ne hk] with u hu h_loc_10071
    exact hF u hu k h_loc_10071
  set rep_top_eq_smul : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) F with h_loc_6618
  have h_loc_5497 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ h_loc_11590 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs1
    exact ⟨hs, by simpa using hs1⟩
  have h_ne_zero_207 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P j s / Q j s ≠ 0 := hlim.eventually_ne hσ
  have h_ne_173 : Tendsto F (𝓝[≠] 0) (𝓝 σ₀) := by
    refine hlim.congr' ?_
    filter_upwards [h_loc_5497, h_ne_zero_207] with s hs hn
    have hq : Q j s ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    exact (hF s hs j hq).symm
  have h_loc_25246 : rep_top_eq_smul 0 = σ₀ := h_ne_173.limUnder_eq
  have h_ne_42 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ S ∧ ‖F t‖ ≤ ‖σ₀‖ + 1 := by
    filter_upwards [h_loc_5497, h_ne_zero_207, h_ne_173.eventually (Metric.closedBall_mem_nhds σ₀ one_pos)]
      with t ht hn hb
    have hq : Q j t ≠ 0 := fun h0 => hn (by rw [h0, div_zero])
    refine ⟨⟨ht, fun hw => hq (h_ne_zero_368 t j hw)⟩, ?_⟩
    rw [dist_eq_norm] at hb
    have := norm_sub_norm_le (F t) σ₀
    linarith
  have h_mem_2177 : ∀ s1 ∈ h_loc_11590, W s1 = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] s1, t ∈ S ∧ ‖F t‖ ≤ C := by
    intro s1 hs1 _
    have hnot : ¬ ∀ᶠ z in 𝓝 s1, W z = 0 := by
      intro exi_115
      obtain ⟨s, hs0, h_ne_zero_630, hWs⟩ := h_loc_8593
      exact hWs (h_analytic_61.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        is_connected_punctured_unit_disk.isPreconnected hs1 exi_115 ⟨hs0, h_ne_zero_630⟩)
    obtain ⟨n, g, hg, hg0, h_le_8422⟩ := (h_analytic_61 s1 hs1).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
    have has_deriv_at_radial_eval : ∀ᶠ z in 𝓝 s1, deriv W z =
        (z - s1) ^ n • deriv g z + ((n : ℂ) * (z - s1) ^ (n - 1) * 1) • g z := by
      filter_upwards [h_le_8422.eventually_nhds, hg.eventually_analyticAt] with z hz h_ne_zero_105
      have hd := (((hasDerivAt_id' z).sub_const s1).pow n).smul h_ne_zero_105.differentiableAt.hasDerivAt
      exact (hd.congr_of_eventuallyEq hz).deriv
    set L : ℂ → ℝ := fun z => ‖g z ⨯₃ deriv g z‖ ^ 2 / ‖g z‖ ^ 4 with hL
    have hLc : ContinuousAt L s1 := by
      have hgd := hg.differentiableAt
      have h_loc_20206 := hg.deriv.differentiableAt
      have hc : ContinuousAt (fun z => g z ⨯₃ deriv g z) s1 :=
        (differentiableAt_pi.2 fun k => differentiable_cross_product_component hgd h_loc_20206 k).continuousAt
      exact ((hc.norm.pow 2).div (hgd.continuousAt.norm.pow 4)
        (pow_ne_zero _ (norm_ne_zero_iff.2 hg0)))
    have h_ne_zero_1086 : ∀ᶠ z in 𝓝 s1, L z < L s1 + 1 :=
      hLc.eventually (gt_mem_nhds (lt_add_one _))
    refine ⟨(L s1 + 1) / m ^ 2 + 1, ?_⟩
    have hopen : ∀ᶠ z in 𝓝[≠] s1, z ∈ h_loc_11590 := nhdsWithin_le_nhds (h_loc_6769.mem_nhds hs1)
    filter_upwards [self_mem_nhdsWithin, hopen, nhdsWithin_le_nhds h_le_8422, nhdsWithin_le_nhds has_deriv_at_radial_eval,
      nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0), nhdsWithin_le_nhds h_ne_zero_1086]
      with z hz h_loc_5154 h_loc_23649 h_lt_573 h_ne_zero_105 h_loc_23182
    have ha : (z - s1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    have h_ne_zero_756 : W z ≠ 0 := by rw [h_loc_23649]; exact smul_ne_zero ha h_ne_zero_105
    refine ⟨⟨h_loc_5154, h_ne_zero_756⟩, ?_⟩
    have homogeneous_pred : ‖W z ⨯₃ deriv W z‖ ^ 2 / ‖W z‖ ^ 4 = L z := by
      rw [h_lt_573, h_loc_23649, cross_scaled_add]
      have hna : ‖(z - s1) ^ n‖ ≠ 0 := norm_ne_zero_iff.2 ha
      simp only [hL, norm_smul, norm_pow] at hna ⊢
      field_simp
    have hb := h_ne_zero_533 z h_loc_5154 h_ne_zero_756
    rw [homogeneous_pred] at hb
    have hb2 : ‖F z‖ ^ 2 ≤ (L s1 + 1) / m ^ 2 :=
      hb.trans (div_le_div_of_nonneg_right h_loc_23182.le (by positivity))
    nlinarith [sq_nonneg (‖F z‖ - 1)]
  have h_diff_36 : DifferentiableOn ℂ rep_top_eq_smul (Metric.ball 0 (1 / 20)) := by
    intro s hs
    have hs1 : ‖s‖ < 1 := by
      have : ‖s‖ < 1 / 20 := by simpa using hs
      linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h0 : s = 0
    · subst h0
      exact differentiable_punctured_limit h_diff_80 _ h_ne_42
    by_cases hWs : W s = 0
    · obtain ⟨C, hC⟩ := h_mem_2177 s ⟨h0, hs1⟩ hWs
      exact differentiable_punctured_limit h_diff_80 C hC
    · exact differentiable_at_punctured_limit h_loc_7408 h_diff_80 ⟨⟨h0, hs1⟩, hWs⟩
  set U : Set ℂ := {s | s ∈ S ∧ ‖s‖ < 1 / 20 ∧ h s ≠ 0} with hU
  have hUopen : IsOpen U := by
    have h1 : IsOpen (S ∩ Metric.ball (0 : ℂ) (1 / 20)) := h_loc_7408.inter Metric.isOpen_ball
    have h2 := (hh.continuousOn.mono (fun s (hs : s ∈ S ∩ Metric.ball (0 : ℂ) (1 / 20)) => hs.1.1)
      ).isOpen_inter_preimage h1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h2 using 1
    ext s
    simp only [hU, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto
  have h_loc_13536 : volume (Metric.ball (0 : ℂ) (1 / 20) \ U) = 0 := by
    have h_loc_17032 : (W ⁻¹' {0} ∩ h_loc_11590).Countable := by
      obtain ⟨s, hs0, hs1, hWs⟩ := h_loc_8593
      have := h_analytic_61.preimage_zero_mem_codiscreteWithin hWs ⟨hs0, hs1⟩ is_connected_punctured_unit_disk
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hch : (h ⁻¹' {0} ∩ h_loc_11590).Countable := by
      obtain ⟨s, hs0, hs1, h_loc_3445⟩ := log_height_linear_family
      have := h_analytic_4.preimage_zero_mem_codiscreteWithin h_loc_3445 ⟨hs0, hs1⟩ is_connected_punctured_unit_disk
      rw [Set.preimage_compl] at this
      exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin this)
    have hsub : Metric.ball (0 : ℂ) (1 / 20) \ U ⊆ {0} ∪ (W ⁻¹' {0} ∩ h_loc_11590) ∪ (h ⁻¹' {0} ∩ h_loc_11590) := by
      rintro s ⟨hs, hsU⟩
      have hs' : ‖s‖ < 1 / 20 := by simpa using hs
      by_cases h0 : s = 0
      · exact Or.inl (Or.inl h0)
      have hD : s ∈ h_loc_11590 := ⟨h0, by linarith⟩
      by_cases hWs : W s = 0
      · exact Or.inl (Or.inr ⟨hWs, hD⟩)
      by_cases h_loc_3445 : h s = 0
      · exact Or.inr ⟨h_loc_3445, hD⟩
      exact absurd ⟨⟨hD, hWs⟩, hs', h_loc_3445⟩ hsU
    exact measure_mono_null hsub
      ((((Set.countable_singleton (0 : ℂ)).union h_loc_17032).union hch).measure_zero volume)
  have hA := h_loc_876 δ G U W (by omega) hG h_le_3485 hUopen (hW.mono fun s hs => hs.1.1) (by
    intro s hs
    refine ⟨h_loc_13771 s hs.1.1.1 hs.1.1.2, hs.1.2, fun s' hs' hc => ?_⟩
    exact hinj s s' hs.1.1.1 hs.2.1 hs'.1.1.1 hs'.2.1 hs.2.2 hs'.2.2 hs.1.2 hs'.1.2 hc)
  have h1 := ContinuousDifferential.norm_sq_le_ball_integral (f := rep_top_eq_smul) (r := 1 / 20) (by norm_num) h_diff_36
  rw [h_loc_25246] at h1
  have h2 : ∫⁻ s in Metric.ball (0 : ℂ) (1 / 20), ENNReal.ofReal (‖rep_top_eq_smul s‖ ^ 2) ≤
      ∫⁻ s in U, ENNReal.ofReal (‖rep_top_eq_smul s‖ ^ 2) := by
    calc _ ≤ ∫⁻ s in U ∪ (Metric.ball (0 : ℂ) (1 / 20) \ U), ENNReal.ofReal (‖rep_top_eq_smul s‖ ^ 2) :=
          lintegral_mono_set fun s hs => by
            by_cases hsU : s ∈ U
            · exact Or.inl hsU
            · exact Or.inr ⟨hs, hsU⟩
      _ ≤ _ := lintegral_union_le _ _ _
      _ = _ := by rw [setLIntegral_measure_zero _ _ h_loc_13536, add_zero]
  have h3 : ∫⁻ s in U, ENNReal.ofReal (‖rep_top_eq_smul s‖ ^ 2) ≤ ∫⁻ s in U,
      ENNReal.ofReal (‖W s ⨯₃ deriv W s‖ ^ 2 / ‖W s‖ ^ 4) * ENNReal.ofReal (1 / m ^ 2) := by
    refine setLIntegral_mono' hUopen.measurableSet fun s hs => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h_loc_5623 : rep_top_eq_smul s = F s :=
      ((h_diff_80 s hs.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    rw [h_loc_5623, ← div_eq_mul_one_div]
    exact h_ne_zero_533 s hs.1.1 hs.1.2
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h3
  have h4 := h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hA zero_le)))
  have h5 : (100 * (δ : ENNReal)) * ENNReal.ofReal (1 / m ^ 2) =
      ENNReal.ofReal (100 * δ * (1 / m ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have par_101 : 0 < m ^ 2 := by positivity
  calc Real.pi * (1 / 20) ^ 2 * ‖σ₀‖ ^ 2 * m ^ 2 ≤ 100 * δ * (1 / m ^ 2) * m ^ 2 :=
        mul_le_mul_of_nonneg_right h4 par_101.le
    _ = 100 * δ := by field_simp

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.AnalyticDerivative_8
