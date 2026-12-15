module

public import P.IsOpenRightHalfPlane_M69340
public import P.SummableWeightedIntegralEstimate_M86562

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set Nat
open com_125.DifferentiableIntegration_1

theorem integrable_on_of_real_iff {u : ℝ → ℝ} {s : Set ℝ} :
    IntegrableOn (fun t => (u t : ℂ)) s ↔ IntegrableOn u s :=
  ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

theorem neg_pow_mul_neg_pow {R : Type*} [CommRing R] (r t : R) (n : ℕ) :
    (-r) ^ n * (-t) ^ n = (r * t) ^ n := by
  rw [← mul_pow, neg_mul_neg]

theorem integrable_on_exp_mul_mono {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => f t * rexp (-σ' * t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => rexp ((σ - σ') * t)) := by fun_prop
  have hm : AEStronglyMeasurable (fun t : ℝ => f t * rexp (-σ' * t))
      (volume.restrict (Ioi 0)) := by
    refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine Integrable.mono h hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

theorem laplace_analytic_extension {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (h_loc_23120 : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) :
    ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0) := by
  intro σ h_le_6533
  by_contra h_loc_10511
  set S : Set ℝ := {τ | IntegrableOn (fun t : ℝ => f t * rexp (-τ * t)) (Ioi 0)} with hS
  have hbelow : ∀ τ ∈ S, σ < τ := fun τ hτ => by
    by_contra h
    exact h_loc_10511 (integrable_on_exp_mul_mono (not_lt.1 h) hτ)
  have eva_108 : S.Nonempty := ⟨σ₁ + 1, hint _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, fun τ hτ => (hbelow τ hτ).le⟩
  set σs := sInf S with h_arg_1281
  have h_ne_zero_788 : σ ≤ σs := le_csInf eva_108 (fun τ hτ => (hbelow τ hτ).le)
  have hgt : ∀ τ : ℝ, σs < τ → τ ∈ S := fun τ hτ => by
    obtain ⟨τ', h_loc_772, hτ'⟩ := exists_lt_of_csInf_lt eva_108 hτ
    exact integrable_on_exp_mul_mono hτ'.le h_loc_772
  have h_le_6355 : σs ≤ σ₁ := by
    by_contra h
    have hmem : (σ₁ + σs) / 2 ∈ S := hint _ (by linarith)
    have := csInf_le hbdd hmem
    linarith
  have h_lt_1168 : σs < σ₂ := lt_of_le_of_lt h_le_6355 h₁₂
  set g : ℝ → ℂ := fun t => (f t : ℂ) with h_arg_10410
  have hgint : ∀ τ : ℝ, σs < τ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := fun τ hτ => by
    have hc : (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) =
        fun t => ((f t * rexp (-τ * t) : ℝ) : ℂ) := by
      funext t
      simp only [h_arg_10410]
      push_cast
      ring_nf
    rw [hc]
    exact integrable_on_of_real_iff.2 (hgt τ hτ)
  have h_mem_1355 : AnalyticOnNhd ℂ (complex_transform_1 g) {s : ℂ | σs < s.re} :=
    (differentiable_on_complex_transform_1 hgint).analyticOnNhd (is_open_right_half_plane_1 σs)
  have h_loc_3986 : ∀ x : ℝ, AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := fun x => by
    rw [show (fun y : ℝ => (y : ℂ)) = ⇑Complex.ofRealCLM from
      funext fun y => (Complex.ofRealCLM_apply y).symm]
    exact Complex.ofRealCLM.analyticAt x
  have h_loc_17422 : ∀ x : ℝ, σs < x → x < σ₂ → F x = complex_transform_1 g x := by
    have h1 : AnalyticOnNhd ℝ (fun x : ℝ => F x) (Ioo σs σ₂) := fun x hx =>
      ((hF x (by linarith [hx.1]) hx.2).restrictScalars (𝕜 := ℝ)).comp (h_loc_3986 x)
    have h2 : AnalyticOnNhd ℝ (fun x : ℝ => complex_transform_1 g x) (Ioo σs σ₂) := fun x hx =>
      ((h_mem_1355 (x : ℂ) (by simpa using hx.1)).restrictScalars (𝕜 := ℝ)).comp (h_loc_3986 x)
    have hx₀ : (σ₁ + σ₂) / 2 ∈ Ioo σs σ₂ := ⟨by linarith, by linarith⟩
    have exi_115 : (fun x : ℝ => F x) =ᶠ[𝓝 ((σ₁ + σ₂) / 2)] (fun x : ℝ => complex_transform_1 g x) := by
      filter_upwards [Ioo_mem_nhds (show σ₁ < (σ₁ + σ₂) / 2 by linarith)
        (show (σ₁ + σ₂) / 2 < σ₂ by linarith)] with x hx
      exact h_loc_23120 x hx.1 hx.2
    intro x hx hx'
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo hx₀ exi_115 ⟨hx, hx'⟩
  obtain ⟨η₁, hη₁, h_arg_12955⟩ := (hF σs (by linarith) h_lt_1168).exists_ball_analyticOnNhd
  set η : ℝ := min η₁ (σ₂ - σs) with h_arg_1263
  have hη : 0 < η := lt_min hη₁ (by linarith)
  have h_analytic_39 : AnalyticOnNhd ℂ F (Metric.ball (σs : ℂ) η) :=
    h_arg_12955.mono (Metric.ball_subset_ball (min_le_left _ _))
  have h_le_8381 : η ≤ σ₂ - σs := min_le_right _ _
  set a : ℝ := σs + η / 4 with h_arg_1638
  set r : ℝ := 3 * η / 8 with h_arg_1849
  have ha : σs < a := by rw [h_arg_1638]; linarith
  have hr : 0 < r := by rw [h_arg_1849]; positivity
  have h_lt_502 : a < σ₂ := by rw [h_arg_1638]; linarith
  have hFa : AnalyticAt ℂ F (a : ℂ) := hF a (by linarith) h_lt_502
  have h_le_3234 : AnalyticAt ℂ (complex_transform_1 g) (a : ℂ) := h_mem_1355 (a : ℂ) (by simpa using ha)
  have h_loc_17799 : F =ᶠ[𝓝 (a : ℂ)] complex_transform_1 g := by
    refine (hFa.frequently_eq_iff_eventually_eq h_le_3234).1 ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx =>
          Set.mem_compl_singleton_iff.2
            (Complex.ofReal_injective.ne (ne_of_gt (show a < x from hx))))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT h_lt_502] with x hx
    exact h_loc_17422 x (lt_trans ha hx.1) hx.2
  have h_loc_8323 : Metric.ball (a : ℂ) (η / 2) ⊆ Metric.ball (σs : ℂ) η := by
    apply Metric.ball_subset_ball'
    have hd : dist (a : ℂ) (σs : ℂ) = η / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      rw [h_arg_1638]
      ring
    rw [hd]
    linarith
  have hdiff : DifferentiableOn ℂ F (Metric.ball (a : ℂ) (η / 2)) :=
    (h_analytic_39.mono h_loc_8323).differentiableOn
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (η / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show a - r - a = -r by ring, abs_neg, abs_of_pos hr, h_arg_1849]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have h_loc_7407 : ∀ n : ℕ, ∀ τ : ℝ, σs < τ → IntegrableOn
      (fun t : ℝ => ((-(t : ℂ)) ^ n * g t) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using hgint τ hτ
    | succ n ih =>
      intro τ hτ
      exact IntegrableOn.congr_fun (integrable_on_mul_laplace_kernel ih τ hτ) (fun t _ => by ring)
        measurableSet_Ioi
  have h_loc_22685 : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ n * (f t * rexp (-a * t))) (Ioi 0) := by
    intro n
    refine Integrable.mono (h_loc_7407 n a ha)
      ((by fun_prop : Continuous fun t : ℝ => t ^ n).aestronglyMeasurable.mul
        (hgt a ha).aestronglyMeasurable) (ae_of_all _ fun t => le_of_eq ?_)
    simp [h_arg_10410, norm_mul, norm_pow, Complex.norm_exp]
    ring
  have h_loc_21937 : ∀ u : ℝ → ℝ,
      (((∫ t in Ioi (0 : ℝ), u t) : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), ((u t : ℝ) : ℂ) :=
    fun u => integral_ofReal.symm
  have h_loc_5629 : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((a - r : ℝ) : ℂ) - (a : ℂ)) ^ n •
      iteratedDeriv n F (a : ℂ) =
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ) := by
    intro n
    rw [h_loc_17799.iteratedDeriv_eq n, iterated_deriv_complex_transform n hgint (by simpa using ha), complex_transform_1,
      smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, h_loc_21937]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [h_arg_10410]
    push_cast
    rw [← neg_pow_mul_neg_pow (r : ℂ) (t : ℂ) n]
    ring
  have h_loc_15213 : HasSum (fun n : ℕ =>
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ))
      (F ((a - r : ℝ) : ℂ)) := by
    convert hT using 1
    funext n
    exact (h_loc_5629 n).symm
  have h_mem_2524 := Complex.summable_ofReal.1 h_loc_15213.summable
  have hint' : a - r ∈ S := summable_weighted_integral_estimate hr.le (le_max_right t₀ 0)
    (fun t ht => hpos t (le_trans (le_max_left _ _) ht.le)) h_loc_22685 h_mem_2524
  have hle := csInf_le hbdd hint'
  rw [← h_arg_1281, h_arg_1638, h_arg_1849] at hle
  linarith

end com_125
