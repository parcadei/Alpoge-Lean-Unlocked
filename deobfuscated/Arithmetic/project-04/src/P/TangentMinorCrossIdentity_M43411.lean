import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core.ContinuousMeasure_6
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def tangent_minor_cross_identity (R : BoundaryClosedFlags Y N) (ξ : Space_1 N) (e : Y → ℂ) (w : Y) : ℝ :=
  (exists_bounded_radical_certificate (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e w‖ ^ 2)

private lemma hyperbolic_bound_nonneg (u : Space_1 N) : 0 ≤ exists_bounded_radical_certificate u := Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_coord_sq_le_energy (u : Space_1 N) : ‖u‖ ^ 2 ≤ exists_bounded_radical_certificate u := by
  have h : ‖u‖ ≤ Real.sqrt (exists_bounded_radical_certificate u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (hyperbolic_bound_nonneg u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (hyperbolic_bound_nonneg u)).1 h

private lemma sum_norm_sq_le_card_mul_norm_sq (u : Space_1 N) : exists_bounded_radical_certificate u ≤ N * ‖u‖ ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma sum_norm_sq_le_twice_diff_add (v ξ : Space_1 N) : exists_bounded_radical_certificate v ≤ 2 * exists_bounded_radical_certificate (v - ξ) + 2 * exists_bounded_radical_certificate ξ := by
  unfold exists_bounded_radical_certificate
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma continuous_complex_coordinate_function : Continuous (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
  unfold exists_bounded_radical_certificate; fun_prop

omit [TopologicalSpace Y] in
private lemma factorial_exponential_estimate (R : BoundaryClosedFlags Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := hyperbolic_bound_nonneg (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma shifted_ratio_nonneg (R : BoundaryClosedFlags Y N) (ξ : Space_1 N) (e : Y → ℂ) (w : Y) : 0 ≤ tangent_minor_cross_identity R ξ e w := by
  unfold tangent_minor_cross_identity; have := hyperbolic_bound_nonneg (R.p w - ξ); have := factorial_exponential_estimate R e w; positivity

private lemma le_add_div_of_mul_le {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma continuous_on_tangent_minor (hS : extend_family_off_zero_locus) {R : BoundaryClosedFlags Y N} (hR : R.radial_contraction_condition) (ξ : Space_1 N) {e : Y → ℂ}
    (he : R.DifferentiablePointGerm e) : ContinuousOn (tangent_minor_cross_identity R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, h_loc_23680, -, -⟩ := hS N Y R hR
  have normalized_weight_parameter_eq := h_loc_23680 e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub normalized_weight_parameter_eq).norm).pow 2
  refine ContinuousOn.div ((continuous_complex_coordinate_function.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (continuous_complex_coordinate_function.comp_continuousOn hp)).add h1) fun w _ => (factorial_exponential_estimate R e w).ne'

private lemma exists_neighborhood_of_binary_fiber (hS : extend_family_off_zero_locus) {R : BoundaryClosedFlags Y N} (hR : R.radial_contraction_condition) {ξ : Space_1 N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.DifferentiablePointGerm e) (hei_103 : ∀ w ∈ R.exists_nearby_value_with_bounded_finset ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.exists_nearby_value_with_bounded_finset ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ tangent_minor_cross_identity R ξ e w ∨ ∃ w₀ ∈ R.exists_nearby_value_with_bounded_finset ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, h_arg_5107, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : Space_1 N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := h_arg_5107 (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have h_mem_1303 : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have exi_115 : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.exists_nearby_value_with_bounded_finset ξ := (hbij ξ h_mem_1303).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds h_mem_1303)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds h_mem_1303] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds h_mem_1303)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, h_arg_12764⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 exi_115)
  set δ' := min (min δ ρ) 1 with prime_measure_eq_3
  have h_lt_214 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := exists_bounded_radical_certificate ξ
  have hs : 0 ≤ s := hyperbolic_bound_nonneg ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have exc_101 : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ exists_bounded_radical_certificate (R.p w) := hyperbolic_bound_nonneg _
  have ha0 : 0 ≤ exists_bounded_radical_certificate (R.p w - ξ) := hyperbolic_bound_nonneg _
  have hP2 := sum_norm_sq_le_twice_diff_add (R.p w) ξ
  by_cases h_le_8549 : δ' ≤ ‖R.p w - ξ‖
  · left
    refine le_add_div_of_mul_le hc1 exc_101 hP0 ?_
    have eventually_det_norm_controls_sum : d ≤ exists_bounded_radical_certificate (R.p w - ξ) :=
      (pow_le_pow_left₀ h_lt_214.le h_le_8549 2).trans (norm_coord_sq_le_energy _)
    have h1 : 1 ≤ exists_bounded_radical_certificate (R.p w - ξ) / d := (one_le_div hd).2 eventually_det_norm_controls_sum
    have hlo_102 : m₁ * (1 + 2 * exists_bounded_radical_certificate (R.p w - ξ) + 2 * s) ≤ exists_bounded_radical_certificate (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : exists_bounded_radical_certificate (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (exists_bounded_radical_certificate (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + exists_bounded_radical_certificate (R.p w)) ≤ m₁ * (1 + 2 * exists_bounded_radical_certificate (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := hlo_102
  · rw [not_le] at h_le_8549
    have h_loc_19740 : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact h_le_8549.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h_loc_8144 : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact h_le_8549.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.exists_nearby_value_with_bounded_finset (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ h_loc_8144).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.exists_nearby_value_with_bounded_finset ξ := (hbij ξ h_mem_1303).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := h_arg_12764 (by rwa [mem_ball] at h_loc_19740) k
    rcases hei_103 _ hmem with h0 | h1
    · left
      have h_loc_18716 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have has_independent_restrictions : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have h_loc_19040 : ‖R.p w - ξ‖ ≤ 1 := h_le_8549.le.trans (min_le_right _ _)
      have haN : exists_bounded_radical_certificate (R.p w - ξ) ≤ N := by
        have := sum_norm_sq_le_card_mul_norm_sq (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h_loc_14038 : 1 + exists_bounded_radical_certificate (R.p w) ≤ M := by simp only [M]; linarith
      unfold tangent_minor_cross_identity
      rw [le_div_iff₀ (factorial_exponential_estimate R e w)]
      have commute_adjoin_of_commute_pow : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have h_le_4608 : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have h_le_5229 : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul commute_adjoin_of_commute_pow (by linarith) (by positivity) hm₂.le
        _ ≤ exists_bounded_radical_certificate (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h_le_5229)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma unique_selected_fiber_index (hS : extend_family_off_zero_locus) {r : ℕ} {R : BoundaryClosedFlags Y N} (hR : R.radial_contraction_condition)
    (ξ : Fin r → Space_1 N) (e : Fin r → Y → ℂ) (he : ∀ j, R.DifferentiablePointGerm (e j))
    (hdisj : ∀ j k w, w ∈ R.exists_nearby_value_with_bounded_finset (ξ j) → e j w = 1 → w ∈ R.exists_nearby_value_with_bounded_finset (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.exists_nearby_value_with_bounded_finset (ξ j)) (h1 : e j w₀ = 1) (wed_100 : R.regular_at_point f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, h_loc_23680, -, -⟩ := hS N Y R hR
  have h_mem_560 : w₀ ∈ R.Ω := hw₀.1
  have h_loc_22714 : R.p w₀ = ξ j := hw₀.2
  obtain ⟨IterateGrowthBounds, h_loc_14091⟩ := wed_100
  have h_mem_1226 : ∀ k, k ≠ j → 0 < tangent_minor_cross_identity R (ξ k) (e k) w₀ := by
    intro k hk
    unfold tangent_minor_cross_identity
    refine div_pos ?_ (factorial_exponential_estimate R (e k) w₀)
    rcases (add_nonneg (hyperbolic_bound_nonneg (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : exists_bounded_radical_certificate (R.p w₀ - ξ k) = 0 := by
        have := hyperbolic_bound_nonneg (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := hyperbolic_bound_nonneg (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := norm_coord_sq_le_energy (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have h_le_7055 : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨h_mem_560, hpk⟩ h_le_7055).symm
  have h_exists_14 : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → tangent_minor_cross_identity R (ξ k) (e k) w₀ / 2 < tangent_minor_cross_identity R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (continuous_on_tangent_minor hS hR (ξ k) (he k)).continuousWithinAt h_mem_560
      filter_upwards [hc.eventually_const_lt (half_lt_self (h_mem_1226 k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (continuous_complex_coordinate_function.comp_continuousOn hp)).add
      (((continuousOn_const.sub (h_loc_23680 _ (he j))).norm).pow 2)).continuousWithinAt h_mem_560
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℝ, M = 1 + exists_bounded_radical_certificate (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := factorial_exponential_estimate R (e j) w₀; rw [h_arg_5284]; linarith
  have h_lt_536 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [h_arg_5284]; exact hden.eventually_lt_const (lt_add_one _)
  have backward_orbit_weight : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt h_mem_560).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, h_arg_4920⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (tangent_minor_cross_identity R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [h_arg_4920]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (h_mem_1226 k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [h_loc_18443]; exact Real.exp_pos _
  refine ⟨IterateGrowthBounds ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [h_loc_14091, h_exists_14, h_lt_536, backward_orbit_weight] with w hfv hw hD h_le_5674
  rw [h_loc_22714] at hfv
  obtain ⟨q, h_arg_1052⟩ : ∃ q : ℝ, q = tangent_minor_cross_identity R (ξ j) (e j) w := ⟨_, rfl⟩
  have tan_101 : 0 ≤ q := h_arg_1052 ▸ shifted_ratio_nonneg R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ IterateGrowthBounds ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (IterateGrowthBounds * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = IterateGrowthBounds ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have h_le_7266 : q * (1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e j w‖ ^ 2) = exists_bounded_radical_certificate (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [h_arg_1052, tangent_minor_cross_identity]; field_simp [(factorial_exponential_estimate R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ exists_bounded_radical_certificate (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := norm_coord_sq_le_energy (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e j w‖ ^ 2) := h_le_7266.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le tan_101
      _ = M * q := mul_comm _ _
  have height_bound_prod : q ^ μ * B ≤ ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_arg_1052, h_arg_4920]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (h_arg_1052 ▸ tan_101) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (h_mem_1226 k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (h_mem_1226 k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : E ≤ Real.exp (L w) := by rw [h_loc_18443]; exact Real.exp_le_exp.2 h_le_5674.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ :=
    mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad height_bound_prod (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ IterateGrowthBounds ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ IterateGrowthBounds ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ IterateGrowthBounds ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = IterateGrowthBounds ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem point_germ_estimate_of_regular_values (hS : extend_family_off_zero_locus) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : BoundaryClosedFlags Y N}
    (hR : R.radial_contraction_condition) (ξ : Fin r → Space_1 N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.DifferentiablePointGerm (e j)) (hei_103 : ∀ j, ∀ w ∈ R.exists_nearby_value_with_bounded_finset (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.exists_nearby_value_with_bounded_finset (ξ j) → e j w = 1 → w ∈ R.exists_nearby_value_with_bounded_finset (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (wed_100 : ∀ j, ∀ w ∈ R.exists_nearby_value_with_bounded_finset (ξ j), e j w = 1 → R.regular_at_point f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((exists_bounded_radical_certificate (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + exists_bounded_radical_certificate (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.exists_nearby_value_with_bounded_finset (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := unique_selected_fiber_index hS hR ξ e he hdisj hL μ hw₀ h1 (wed_100 j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ tangent_minor_cross_identity R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.exists_nearby_value_with_bounded_finset (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    exists_neighborhood_of_binary_fiber hS hR (hξ j) (he j) (hei_103 j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.exists_nearby_value_with_bounded_finset (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, h_arg_8348⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ)
  have h_le_522 : 0 ≤ Real.exp (L w) * ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (shifted_ratio_nonneg _ _ _ _) μ)
  by_cases szp_100 : ∀ j, c j ≤ tangent_minor_cross_identity R (ξ j) (e j) w
  · have height_bound_prod : cc ≤ ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (szp_100 j) μ
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left height_bound_prod (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, tangent_minor_cross_identity R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_522
  · rw [not_forall] at szp_100
    obtain ⟨j, hj⟩ := szp_100
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, tangent_minor_cross_identity R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((h_arg_8348 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) h_le_522
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h_le_522

end w_arith.PolynomialLinearAlgebra_1.Core.ContinuousMeasure_6
