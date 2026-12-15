import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.QuadraticWeightSmul_M46793
import P.UniformBoundOnCompactFlats_M97394
import P.QuadraticWeightSmul_M12396
import P.ExistsSmoothCutoffBoundedDerivative_M04960
import P.ContDiffRadicalCertificate_M21324

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

private lemma second_form_const_mul (hL : matrix_analyticity_hypothesis) {f : Space_1 n → ℝ} {z : Space_1 n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : Space_1 n) : mem_weight_subgroup_of_block_diagonal (fun x => m * f x) z u = m * mem_weight_subgroup_of_block_diagonal f z u := by
  have h := hL.2.2.1 (Space_1 n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma admissible_weight_restrict_mul {Ω Ω' : Set (Space_1 n)} {w : Space_1 n → ℝ} {m : ℝ} (hw : admissible_weight_1 Ω w)
    (h_mem_2487 : Ω' ⊆ Ω) (hm : 0 ≤ m) : admissible_weight_1 Ω' (fun z => m * w z) := by
  obtain ⟨⟨h_loc_8737, hlb⟩, h_loc_21451⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v wed_100 => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((h_loc_8737 x (h_mem_2487 hx)).mono h_mem_2487) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (h_mem_2487 hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := h_loc_21451 y v (fun ζ hζ => h_mem_2487 (wed_100 ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma lintegral_le_of_ball_cover {N : ℕ} {f : Space_1 n → ENNReal} {B : Set (Space_1 n)}
    {p : Fin N → Space_1 n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases eva_108 : (B ∩ ball (p j) t).Nonempty
          · exact hloc j eva_108
          · rw [not_nonempty_iff_eq_empty.1 eva_108, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma cutoff_derivative_estimate (hH : analytic_map_measure_condition) {χ : Space_1 n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (Space_1 n)} {y : Space_1 n} {H : Space_1 n → ℂ}
    {W V : Space_1 n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (h_le_8008 : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (h_loc_20960 : DifferentiableOn ℂ H (ball y (R * s)))
    (h_loc_11970 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (h_loc_21019 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : Space_1 n → ℂ, analytic_on_domain_1 U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      paired_integrals_eq_diagonal U (fun z => exists_bounded_radical_certificate fun j => directional_derivative g z (drop_nonpos_of_zero_direction j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ paired_integrals_eq_diagonal U (fun z => ‖g z‖ ^ 2) W := by
  have h_lt_515 : 0 < R * s := by positivity
  have h_analytic_40 : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H h_loc_20960).1
  obtain ⟨mem_bot_of_is_algebraic, h_loc_5981, h_arg_6681, h_loc_14390, hgd⟩ := AnalyticContinuity_10.rescaled_cutoff_estimate hχ h1 hsupp hK h_lt_515 h_analytic_40
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨mem_bot_of_is_algebraic, h_loc_5981, h_arg_6681.trans hU⟩, h_arg_6681, ?_, ?_⟩
  · have h_ne_zero_368 : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z, ENNReal.ofReal ((exists_bounded_radical_certificate fun j => directional_derivative (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (drop_nonpos_of_zero_direction j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with h_loc_15940
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [h_loc_15940.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have h_mem_572 : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [h_loc_15940.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have hle_101 := h_loc_21019 z h_mem_572 (by rw [mul_assoc]; exact h_loc_15940.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (exists_bounded_radical_certificate fun j => directional_derivative (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (drop_nonpos_of_zero_direction j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [paired_integrals_eq_diagonal]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => exists_ad_nilpotent_eigenvector_of_row_pairings z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul h_ne_zero_368]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [paired_integrals_eq_diagonal]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine h_loc_11970.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have coordinate_height_bound_one : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le h_le_8008
        _ = δ * (R * s) := by ring
    have h_mem_1236 : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [h_loc_14390 z coordinate_height_bound_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z h_mem_1236))) (sq_nonneg _)

private lemma denominator_error_lt_threshold {has_scaled_derivative_denominators Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (hlo_102 : has_scaled_derivative_denominators * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    has_scaled_derivative_denominators * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : has_scaled_derivative_denominators * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (has_scaled_derivative_denominators * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hlo_102 (by positivity)

private lemma exists_scale_and_small_parameter (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have h_loc_1940 : 0 < E := by
    rw [h_loc_18443]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, h_arg_14139⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, h_le_6186⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have h_le_7490 : 4 ≤ R := (le_max_left _ _).trans h_le_6186
  have hlo_118 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have h_le_8008 : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans h_le_6186
    rw [div_le_iff₀ hδ] at h
    linarith
  have h_lt_366 : 0 < R * σ := mul_pos hlo_118 hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), h_le_7490, h_le_8008,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with h_arg_5288
    have h_le_2379 : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have h_le_389 : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have h_le_3157 : E ≤ τ * R ^ (2 * n) := by
      rw [h_loc_18443, h_arg_5288, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have polynomial_valuation_data : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h_le_5481 : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [h_arg_14139]
      have := mul_le_mul_of_nonneg_left polynomial_valuation_data hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right h_le_3157 (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have h_le_4907 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have abv_100 : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem analytic_differentiability_property_1 : analytic_local_property_of_derivative_bounds := by
  intro hL hH hP h_loc_22687 h_mem_2232 h_le_2234 h_loc_7162 h_loc_16511 h_loc_12228 h_loc_16078 n y₀ r b c w hn hr hc hw hb hd
  have h_loc_22876 : admissible_weight_1 (ball y₀ r) w := MatrixOperatorBounds.admissible_weight_of_positive_bound hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, h_arg_12287⟩ := h_loc_22687 n
  have h_loc_20588 := h_arg_12287 (ball y₀ r) w ρ isOpen_ball h_loc_22876 hρ
  obtain ⟨Λ₀, hG⟩ := h_loc_7162 n y₀ r b w ρ hr h_loc_22876 hb hρ
  generalize h_loc_7129 : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), scaled_weight_operator ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ₀} = G at hG
  have h_measurable_43 : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      scaled_weight_operator ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← h_loc_7129] at ha
    exact ha
  obtain ⟨Λ, h_arg_9361⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have h_le_4055 : 1 ≤ Λ := h_arg_9361 ▸ le_max_right _ _
  have h_le_7423 : Λ₀ ≤ Λ := h_arg_9361 ▸ le_max_left _ _
  have h_le_3902 : 0 < Λ := by linarith
  obtain ⟨l, h_arg_66⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have hlo_200 : 0 < l := by rw [h_arg_66]; positivity
  have h_gt_5 : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (scaled_weight_operator ρ s w) z ∧ w z ≤ scaled_weight_operator ρ s w z ∧
      ∀ u, l * exists_bounded_radical_certificate u ≤ mem_weight_subgroup_of_block_diagonal (scaled_weight_operator ρ s w) z u ∧ mem_weight_subgroup_of_block_diagonal (scaled_weight_operator ρ s w) z u ≤ Λ * exists_bounded_radical_certificate u := by
    intro s hs z hz trace_bound_of_entry_bounds
    obtain ⟨hcd, hle, -⟩ := h_loc_20588.2 s hs z hz
    have dif_105 := h_mem_2232 n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := h_le_2234 n _ z c hc (hcd.of_le (by simp)) dif_105
    refine ⟨hcd, hle, fun u => ⟨h_arg_66 ▸ h2 Λ trace_bound_of_entry_bounds u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right trace_bound_of_entry_bounds (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := h_loc_16511 n
  obtain ⟨σ, h_arg_14565⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have h_le_6533 : 0 < σ := by rw [h_arg_14565]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := h_arg_14565 ▸ min_le_left _ _
  have h_le_6449 : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := h_arg_14565 ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := h_loc_12228 n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, h_arg_5083, hχ, -, h1, hsupp, hK⟩ := AnalyticContinuity_10.exists_smooth_cutoff_bounded_derivative n
  obtain ⟨c', hc', h_loc_14862⟩ := h_loc_16078 n G hG
  intro has_scaled_derivative_denominators
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, h_le_7490, h_le_8008, h_le_4907, hτ1, h_loc_17262, h_loc_6168, hlo_102⟩ := exists_scale_and_small_parameter hn
    (Y := has_scaled_derivative_denominators * (n * h_arg_5083 ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := has_scaled_derivative_denominators + 1) (by positivity) hβ h_le_6533 hc'
    (by have := has_scaled_derivative_denominators.2; linarith) hδ
  have hlo_118 : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := FiniteMeasureSum_7.uniform_bound_on_compact_flats n (2 * R) (by linarith)
  refine ⟨τ, ⟨h_le_4907, hτ1⟩, ?_⟩
  have eval2_smul_of_is_homogeneous : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using eval2_smul_of_is_homogeneous.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos hlo_118 (div_pos h_le_6533 (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (h_loc_14862 (1 / (2 * R)) (by positivity)), eval2_smul_of_is_homogeneous.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m h_loc_542 h_le_6621 hm1
  generalize h_arg_579 : σ / √(m : ℝ) = s at h_loc_542 h_le_6621
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := h_arg_579 ▸ div_pos h_le_6533 (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← h_arg_579, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have h_lt_303 : s < r / 100 := h_le_6621.trans_le (min_le_left _ _)
  have h_lt_54 : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := h_le_6621.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have h_lt_515 : 0 < R * s := mul_pos hlo_118 hs0
  have h_lt_687 : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, h_loc_24887, hdisj, h_loc_17519⟩ := h_loc_542
  have h_loc_2946 : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have nonvanishing_on_closed_ball_of_frequently : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have h_loc_19040 : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      local_differential_value (scaled_weight_operator ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (h_measurable_43 a ha).1
    refine ⟨nonvanishing_on_closed_ball_of_frequently z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((h_measurable_43 a ha).2 s ⟨hs0, h_lt_303⟩).2 z hz).trans h_le_7423
  have h_mem_155 : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * scaled_weight_operator ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (h_measurable_43 a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine AnalyticDerivative_6.local_weighted_integral_bound hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * scaled_weight_operator ρ s w z) (L := m * Λ) hs0 (by positivity)
      (admissible_weight_restrict_mul h_loc_22876 hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, trace_bound_of_entry_bounds⟩ := h_loc_19040 a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := h_gt_5 s hs0 z hcz trace_bound_of_entry_bounds
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [second_form_const_mul hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := h_loc_19040 a ha z hz'
      exact mul_le_mul_of_nonneg_left (h_loc_20588.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((h_measurable_43 a ha).2 s ⟨hs0, h_lt_303⟩).1
      have h1 : (m : ℝ) * (scaled_weight_operator ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * scaled_weight_operator ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (scaled_weight_operator ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := h_le_6449
  have h_loc_5548 : ∀ i : Fin k, ∃ g : Space_1 n → ℂ, analytic_on_domain_1 (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (has_scaled_derivative_denominators : ENNReal) * paired_integrals_eq_diagonal (ball y₀ r) (fun z => exists_bounded_radical_certificate fun j => directional_derivative g z (drop_nonpos_of_zero_direction j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have h_lt_458 : dist (y i) y₀ < r / 2 := (h_measurable_43 _ (h_loc_24887 i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * scaled_weight_operator ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * exists_bounded_radical_certificate u ≤ s ^ 2 * mem_weight_subgroup_of_block_diagonal (fun x => (m : ℝ) * scaled_weight_operator ρ s w x) z u ∧
          s ^ 2 * mem_weight_subgroup_of_block_diagonal (fun x => (m : ℝ) * scaled_weight_operator ρ s w x) z u ≤ σ ^ 2 * Λ * exists_bounded_radical_certificate u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := h_loc_17519 i z hz
      rw [h_loc_2946] at hza
      obtain ⟨hcz, trace_bound_of_entry_bounds⟩ := h_loc_19040 a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := h_gt_5 s hs0 z hcz trace_bound_of_entry_bounds
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [second_form_const_mul hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * mem_weight_subgroup_of_block_diagonal (scaled_weight_operator ρ s w) z u) = σ ^ 2 * mem_weight_subgroup_of_block_diagonal (scaled_weight_operator ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, h_loc_20960, h_loc_11970, h_loc_21019⟩ := SmoothComplexMaps.exists_holomorphic_function_of_bounds hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * scaled_weight_operator ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := nonvanishing_on_closed_ball_of_frequently z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (h_loc_20588.2 s hs0 z hcz).2.1 hm0.le
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * scaled_weight_operator ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz h_diff_64
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact h_diff_64
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (h_loc_21019 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad (le_max_right _ _)))
    obtain ⟨g, h_loc_1514, h_arg_6681, h_loc_12047, h_arg_6085⟩ := cutoff_derivative_estimate hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * scaled_weight_operator ρ s w x) hs0 h_le_7490 h_le_8008
      (by positivity) hcb h_loc_20960 h_loc_11970 exists_ad_nilpotent_eigenvector_of_row_pairings hWV
    refine ⟨g, h_loc_1514, h_arg_6681, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * scaled_weight_operator ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine lintegral_le_of_ball_cover hp fun j eva_108 => ?_
      obtain ⟨z, coordinate_height_bound_one, hz2⟩ := eva_108
      obtain ⟨a, ha, hza⟩ := h_loc_17519 i z coordinate_height_bound_one
      rw [h_loc_2946] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (h_mem_155 a ha)
    have h_loc_7041 : (has_scaled_derivative_denominators : ℝ) * (n * h_arg_5083 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (has_scaled_derivative_denominators : ℝ) * (n * h_arg_5083 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = has_scaled_derivative_denominators * (n * h_arg_5083 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ has_scaled_derivative_denominators * (n * h_arg_5083 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := hlo_102
    calc (has_scaled_derivative_denominators : ENNReal) * paired_integrals_eq_diagonal (ball y₀ r) (fun z => exists_bounded_radical_certificate fun j => directional_derivative g z (drop_nonpos_of_zero_direction j))
          (fun z => (m : ℝ) * w z)
        ≤ (has_scaled_derivative_denominators : ENNReal) * (ENNReal.ofReal (n * h_arg_5083 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact h_loc_12047.trans (by gcongr)
      _ = ENNReal.ofReal ((has_scaled_derivative_denominators : ℝ) * (n * h_arg_5083 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (denominator_error_lt_threshold hs0 hlo_118 hms h_loc_7041)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * paired_integrals_eq_diagonal (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using h_loc_5548
  have hw0 : (m : ℝ) • (w + τ • (0 : Space_1 n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have h_lt_366 : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (has_scaled_derivative_denominators : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (has_scaled_derivative_denominators : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = has_scaled_derivative_denominators * τ * (R * σ) ^ (2 * n) := by
            rw [← h_lt_366]; ring
        _ ≤ (has_scaled_derivative_denominators + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := h_loc_6168
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (h_measurable_43 _ (h_loc_24887 i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact h_loc_17262
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end w_arith.Hyperbolic_1
