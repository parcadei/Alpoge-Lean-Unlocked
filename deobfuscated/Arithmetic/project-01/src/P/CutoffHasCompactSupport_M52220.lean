import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.SemicontinuousIntegrals

variable {n : ℕ} {ρ : Space_1 n → ℝ}

private lemma norm_lt_one_of_cutoff_ne_zero (hρ : LipschitzCutoff ρ) {ζ : Space_1 n} (h : ρ ζ ≠ 0) : ‖ζ‖ < 1 := by
  have := hρ.2.2.1 (subset_tsupport ρ (Function.mem_support.mpr h))
  simpa [mem_ball_zero_iff] using this

private lemma add_smul_mem_ball {y ζ : Space_1 n} {s : ℝ} (hs : 0 < s) (hζ : ‖ζ‖ < 1) :
    y + s • ζ ∈ ball y s := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  nlinarith [norm_nonneg ζ]

private lemma cutoff_has_compact_support (hρ : LipschitzCutoff ρ) : HasCompactSupport ρ :=
  isCompact_of_isClosed_isBounded (isClosed_tsupport ρ) (isBounded_ball.subset hρ.2.2.1)

private lemma integrable_cutoff (hρ : LipschitzCutoff ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport (cutoff_has_compact_support hρ)

private lemma measurable_indicator_upper_semicontinuous {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ}
    (h_mem_2487 : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) : Measurable (Ω.indicator w) := by
  refine measurable_of_Iio fun c => ?_
  have hopen : IsOpen (Ω ∩ w ⁻¹' Iio c) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := hw x hx.1 c hx.2
    rw [nhdsWithin_eq_nhds.mpr (h_mem_2487.mem_nhds hx.1)] at h
    exact Filter.inter_mem (h_mem_2487.mem_nhds hx.1) h
  have he : Ω.indicator w ⁻¹' Iio c = (Ω ∩ w ⁻¹' Iio c) ∪ (Ωᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' Iio c) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx, Set.indicator]
  rw [he]
  exact hopen.measurableSet.union (h_mem_2487.measurableSet.compl.inter (measurable_const measurableSet_Iio))


theorem abs_scaled_weight_le {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {w : Space_1 n → ℝ} {b : ℝ} {y : Space_1 n}
    {s : ℝ} (hs : 0 < s) (hb : ∀ x ∈ ball y s, |w x| ≤ b) : |scaled_weight_operator ρ s w y| ≤ b := by
  have h1 : ‖scaled_weight_operator ρ s w y‖ ≤ ∫ ζ, ρ ζ * b := by
    refine norm_integral_le_of_norm_le ((integrable_cutoff hρ).mul_const b) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _ (add_smul_mem_ball hs (norm_lt_one_of_cutoff_ne_zero hρ h))) (hρ.2.1 ζ)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at h1
  simpa [Real.norm_eq_abs] using h1

theorem scaled_weight_estimate_1 {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {Ω : Set (Space_1 n)} {w : Space_1 n → ℝ}
    {b : ℝ} (h_mem_2487 : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) (hb : ∀ y ∈ Ω, |w y| ≤ b) {y : Space_1 n}
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hy : closedBall y (s + ε) ⊆ Ω) :
    scaled_weight_operator ρ s (scaled_weight_operator ρ ε w) y = scaled_weight_operator ρ ε (scaled_weight_operator ρ s w) y := by
  have hmeas : Measurable (Ω.indicator w) := measurable_indicator_upper_semicontinuous h_mem_2487 hw
  have hmem : ∀ ζ ζ' : Space_1 n, ρ ζ ≠ 0 → ρ ζ' ≠ 0 → y + s • ζ + ε • ζ' ∈ Ω := by
    intro ζ ζ' h h'
    apply hy
    rw [mem_closedBall, dist_eq_norm]
    have e : y + s • ζ + ε • ζ' - y = s • ζ + ε • ζ' := by abel
    rw [e]
    calc ‖s • ζ + ε • ζ'‖ ≤ ‖s • ζ‖ + ‖ε • ζ'‖ := norm_add_le _ _
      _ ≤ s + ε := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hε]
        nlinarith [norm_lt_one_of_cutoff_ne_zero hρ h, norm_lt_one_of_cutoff_ne_zero hρ h', norm_nonneg ζ, norm_nonneg ζ']
  let G : Space_1 n → Space_1 n → ℝ := fun ζ ζ' => ρ ζ * (ρ ζ' * w (y + s • ζ + ε • ζ'))
  have hG : ∀ ζ ζ', G ζ ζ' = ρ ζ * (ρ ζ' * Ω.indicator w (y + s • ζ + ε • ζ')) := by
    intro ζ ζ'
    by_cases h : ρ ζ = 0
    · simp [G, h]
    by_cases h' : ρ ζ' = 0
    · simp [G, h']
    simp [G, Set.indicator_of_mem (hmem ζ ζ' h h')]
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h_integrable_55 := integrable_cutoff hρ
    have hc : Measurable ρ := hρ.1.continuous.measurable
    refine Integrable.mono' ((h_integrable_55.mul_prod h_integrable_55).mul_const b) ?_ (Eventually.of_forall ?_)
    · have he : Function.uncurry G = fun p : Space_1 n × Space_1 n => ρ p.1 * (ρ p.2 * Ω.indicator w (y + s • p.1 + ε • p.2)) := by
        funext p
        exact hG p.1 p.2
      rw [he]
      have hcomp : Measurable (fun p : Space_1 n × Space_1 n => y + s • p.1 + ε • p.2) :=
        (by fun_prop : Continuous (fun p : Space_1 n × Space_1 n => y + s • p.1 + ε • p.2)).measurable
      exact ((hc.comp measurable_fst).mul ((hc.comp measurable_snd).mul (hmeas.comp hcomp))).aestronglyMeasurable
    · rintro ⟨ζ, ζ'⟩
      simp only [Function.uncurry_apply_pair, G]
      by_cases h : ρ ζ = 0
      · simp [h]
      by_cases h' : ρ ζ' = 0
      · simp [h']
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ),
        abs_of_nonneg (hρ.2.1 ζ'), Real.norm_eq_abs]
      have hwb := hb _ (hmem ζ ζ' h h')
      have h1 := hρ.2.1 ζ
      have h2 := hρ.2.1 ζ'
      calc ρ ζ * (ρ ζ' * |w (y + s • ζ + ε • ζ')|) ≤ ρ ζ * (ρ ζ' * b) := by gcongr
        _ = ρ ζ * ρ ζ' * b := by ring
  have hL : scaled_weight_operator ρ s (scaled_weight_operator ρ ε w) y = ∫ ζ, ∫ ζ', G ζ ζ' := by
    simp only [scaled_weight_operator, G]
    congr 1
    funext ζ
    exact (integral_const_mul _ _).symm
  have hR : scaled_weight_operator ρ ε (scaled_weight_operator ρ s w) y = ∫ ζ', ∫ ζ, G ζ ζ' := by
    simp only [scaled_weight_operator, G]
    congr 1
    funext ζ'
    rw [← integral_const_mul]
    congr 1
    funext ζ
    rw [add_right_comm y (ε • ζ')]
    ring
  rw [hL, hR, integral_integral_swap hint]

theorem tendsto_scaled_weight {n : ℕ} {ρ : Space_1 n → ℝ} (hρ : LipschitzCutoff ρ) {f : Space_1 n → ℝ}
    {z : Space_1 n} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (ball z δ)) :
    Tendsto (fun ε => scaled_weight_operator ρ ε f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have hcont : ContinuousAt f z := hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun ε hε h_loc_25206 => ?_⟩
  have hε0 : 0 < ε := hε
  have h_lt_1158 : ε < min δ δ₁ := by simpa [Real.dist_eq, abs_of_pos hε0] using h_loc_25206
  have hint : Integrable (fun ζ => ρ ζ * f (z + ε • ζ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (cutoff_has_compact_support hρ).mul_right
    refine continuous_iff_continuousAt.mpr fun h_loc_4676 => ?_
    by_cases hζ : h_loc_4676 ∈ tsupport ρ
    · have hb : ‖h_loc_4676‖ < 1 := by simpa [mem_ball_zero_iff] using hρ.2.2.1 hζ
      have hz : z + ε • h_loc_4676 ∈ ball z δ :=
        ball_subset_ball (le_of_lt   (lt_of_lt_of_le h_lt_1158 (min_le_left _ _))) (add_smul_mem_ball hε0 hb)
      exact hρ.1.continuous.continuousAt.mul
        ((hf.continuousAt (isOpen_ball.mem_nhds hz)).comp (f := fun ζ => z + ε • ζ) (x := h_loc_4676)
          (by fun_prop))
    · have h0 : ρ =ᶠ[𝓝 h_loc_4676] 0 := notMem_tsupport_iff_eventuallyEq.mp hζ
      refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun x hx => ?_)
      simp only [Pi.zero_apply] at hx
      simp [hx]
  have heq : scaled_weight_operator ρ ε f z - f z = ∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z) := by
    rw [integral_sub hint ((integrable_cutoff hρ).mul_const _), integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hle : ‖∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z)‖ ≤ ∫ ζ, ρ ζ * (η / 2) := by
    refine norm_integral_le_of_norm_le ((integrable_cutoff hρ).mul_const _) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hm := add_smul_mem_ball (y := z) hε0 (norm_lt_one_of_cutoff_ne_zero hρ h)
      have hd : dist (z + ε • ζ) z < δ₁ :=
        lt_of_lt_of_le (mem_ball.mp hm) (le_of_lt (lt_of_lt_of_le h_lt_1158 (min_le_right _ _)))
      exact le_of_lt (by simpa [Real.dist_eq] using h₁ hd)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hle
  rw [Real.dist_eq, heq]
  exact lt_of_le_of_lt hle (half_lt_self hη)

end w_arith.Hyperbolic_1.SemicontinuousIntegrals
