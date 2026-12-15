module

public import Mathlib

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

noncomputable def zeta_error (x : ℝ) : ℝ := (Ici (1 : ℝ)).indicator Int.fract x

noncomputable def zeta_analytic_factor (s : ℂ) : ℂ := mellin (fun x : ℝ => (zeta_error x : ℂ)) (-s)

lemma integer_profile_nonneg (x : ℝ) : 0 ≤ zeta_error x :=
  Set.indicator_nonneg (fun y _ => Int.fract_nonneg y) x

lemma integer_weight_le_one (x : ℝ) : zeta_error x ≤ 1 := by
  unfold zeta_error
  by_cases hx : x ∈ Ici (1 : ℝ)
  · rw [Set.indicator_of_mem hx]; exact (Int.fract_lt_one x).le
  · rw [Set.indicator_of_notMem hx]; norm_num

lemma measurable_counting_function : Measurable zeta_error :=
  (measurable_fract (R := ℝ)).indicator measurableSet_Ici

lemma counting_function_zero_below_one {x : ℝ} (hx : x < 1) : zeta_error x = 0 :=
  Set.indicator_of_notMem (by simpa using hx) _

theorem differentiable_at_zeta_remainder {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zeta_analytic_factor s := by
  have hloc : LocallyIntegrableOn (fun x : ℝ => (zeta_error x : ℂ)) (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine locallyIntegrable_iff.2 fun K hK => ?_
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const hK.measure_lt_top.ne)
      (Complex.measurable_ofReal.comp measurable_counting_function).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integer_profile_nonneg x)]
    exact integer_weight_le_one x
  have htop : (fun x : ℝ => (zeta_error x : ℂ)) =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [neg_zero, Real.rpow_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integer_profile_nonneg x), norm_one, one_mul]
    exact integer_weight_le_one x
  have hbot : (fun x : ℝ => (zeta_error x : ℂ)) =O[𝓝[>] 0] (· ^ (-((-s).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [counting_function_zero_below_one hx.2]
    simp
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by rw [Complex.neg_re]; linarith) hbot (by linarith)
  exact h.comp s differentiableAt_id.neg

lemma real_mellin_integral (σ : ℝ) :
    zeta_analytic_factor σ = ((∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * zeta_error t : ℝ) : ℂ) := by
  rw [zeta_analytic_factor, mellin, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
  push_cast
  ring_nf

lemma mellin_integral_nonneg (σ : ℝ) :
    0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * zeta_error t :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (integer_profile_nonneg t)

lemma mellin_integral_eq_term_tsum {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * zeta_error t = ZetaAsymptotics.termTSum σ := by
  have h1 : ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * zeta_error t =
      ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) * zeta_error t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) fun x hx => ?_
    have hx1 : x ≤ 1 := not_lt.1 hx.2
    rcases hx1.lt_or_eq with hlt | heq
    · rw [counting_function_zero_below_one hlt, mul_zero]
    · rw [heq, zeta_error, Set.indicator_of_mem (mem_Ici.2 le_rfl), Int.fract_one, mul_zero]
  have hU : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      have hc : (1 : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hx (Nat.le_ceil x)
      have h2 : 2 ≤ ⌈x⌉₊ := by exact_mod_cast hc
      have h3 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      refine ⟨⌈x⌉₊ - 2, ?_, ?_⟩
      · rw [Nat.cast_sub h2]; push_cast; linarith
      · rw [Nat.cast_sub h2]; push_cast; linarith [Nat.le_ceil x]
    · rintro ⟨n, hn, -⟩
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hxm hxn => hmn ?_
    have h1 : (m : ℝ) < n + 1 := by linarith [hxm.1, hxn.2]
    have h2 : (n : ℝ) < m + 1 := by linarith [hxn.1, hxm.2]
    have h_loc_21736 : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  have hint : IntegrableOn (fun t : ℝ => t ^ (-σ - 1) * zeta_error t) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) one_pos)
      ((measurable_id.pow_const _).mul measurable_counting_function).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have exc_101 : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg exc_101, abs_of_nonneg (integer_profile_nonneg t)]
    exact mul_le_of_le_one_right exc_101 (integer_weight_le_one t)
  rw [h1, hU] at *
  have hs := hasSum_integral_iUnion (fun n => measurableSet_Ioc) hd hint
  rw [ZetaAsymptotics.termTSum, ← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [ZetaAsymptotics.term, intervalIntegral.integral_of_le (by push_cast; linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  push_cast
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := by linarith [hx.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hfr : zeta_error x = x - (n + 1) := by
    rw [zeta_error, Set.indicator_of_mem (mem_Ici.2 (by linarith [hx.1,
      (n.cast_nonneg : (0 : ℝ) ≤ n)]))]
    exact Int.fract_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2], ⟨n + 1, by push_cast; ring⟩⟩
  rw [hfr, show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, div_eq_mul_inv, mul_comm]

lemma regularized_zeta_real_eq {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta₁ σ = σ - σ * (σ - 1) * zeta_analytic_factor σ := by
  have eva_108 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have h1 : riemannZeta₁ σ = (σ - 1) * riemannZeta σ := by
    rw [riemannZeta_eq_inv_sub_mul eva_108, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 eva_108), one_mul]
  have h2 : riemannZeta σ = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 := ZetaAsymptotics.zeta_limit_aux1 hσ
  rw [h1, h2, real_mellin_integral, mellin_integral_eq_term_tsum (by linarith)]
  have h4 : (σ - 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
      σ - σ * (σ - 1) * ZetaAsymptotics.termTSum σ := by
    have hs1 : σ - 1 ≠ 0 := by linarith
    have h5 : (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ) =
        1 / (σ - 1) + (1 - σ * ZetaAsymptotics.termTSum σ) := by linarith
    rw [h5]
    field_simp
    ring
  exact_mod_cast h4

lemma regularized_zeta_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * zeta_analytic_factor s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ {s : ℂ | 0 < s.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * zeta_analytic_factor s) {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    exact (differentiableAt_id.sub ((differentiableAt_id.mul
      (differentiableAt_id.sub_const 1)).mul (differentiable_at_zeta_remainder hz))).differentiableWithinAt
  have ht : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
      have h5 := (Complex.continuous_ofReal.tendsto 2).comp h0
      rw [Complex.ofReal_ofNat] at h5
      exact h5
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have abv_100 : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by exact_mod_cast h
      have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have h_exists_106 : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta₁ z = z - z * (z - 1) * zeta_analytic_factor z := by
    refine ht.frequently (Frequently.of_forall fun n => regularized_zeta_real_eq ?_)
    have h7 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt (r := 0)).isPreconnected
    (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) h_exists_106 hs

theorem riemann_zeta_ne_zero_of_mem_unit {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have eva_108 : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have coordinate_height_bound_one : riemannZeta₁ σ = 0 := by
    have h2 := riemannZeta_eq_inv_sub_mul eva_108
    rw [hz] at h2
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 eva_108))
    · exact h
  rw [regularized_zeta_eq_of_re_pos (by simpa using h0), real_mellin_integral] at coordinate_height_bound_one
  have hI := mellin_integral_nonneg σ
  set I := ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * zeta_error t
  have h3 : σ - σ * (σ - 1) * I = 0 := by exact_mod_cast coordinate_height_bound_one
  have h4 : 0 ≤ σ * (1 - σ) * I := mul_nonneg (mul_nonneg h0.le (by linarith)) hI
  nlinarith

end com_125
