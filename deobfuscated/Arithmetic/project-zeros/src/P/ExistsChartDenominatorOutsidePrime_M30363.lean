module

public import P.WeightedNormMulLe_M04716
public import P.ExistsUpperTriangularFactor_M92634
public import P.AnalyticZeroCountBound_M06376
public import P.FactoredAnalyticZeroEstimate_M05478
public import P.NormSubLeAddOfBounds_M70364
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace local_height_control

theorem log_deriv_prod_linear_mul {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have h_ne_zero_105 : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have h_loc_24996 : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP h_ne_zero_105 (by fun_prop) (hg z), h_loc_24996,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem integral_poisson_kernel_le_pi (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem exists_chart_denominator_outside_prime (D : FiniteComplexExpansion sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := ComplexZeroEstimates.exists_log_deriv_disk_bound
  set C := D.C with h_loc_13171
  set B := D.B with h_arg_4920
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with h_loc_17518
  set h_loc_19327 := a / Real.log 2 + |B| with h_arg_7841
  set h_loc_23932 := 1 + Real.log 14 / Real.log (15 / 14) with h_arg_2858
  set L := (1 / Real.log (15 / 14) + |K| * h_loc_23932) * h_loc_19327 with h_loc_21268
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_12444 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_le_6182 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h_lt_101 : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) h_loc_12444)
  have h_loc_14361 : 0 ≤ h_loc_19327 := add_nonneg (div_nonneg ha0 exc_100.le) (abs_nonneg B)
  have h_le_5757 : 0 ≤ h_loc_23932 := add_nonneg zero_le_one (div_nonneg h_le_6182 h_lt_101.le)
  have h_le_4169 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one h_lt_101.le)
    (mul_nonneg (abs_nonneg K) h_le_5757)) h_loc_14361
  refine ⟨L, h_le_4169, fun k c hc => ?_⟩
  set x := |c.im| with h_arg_1444
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.differential_condition_on k c (by rw [hc]; norm_num)
  have h_loc_5494 : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have hei_109 : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← h_loc_5494] at h
  have h_lt_213 : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.finrank_span_aeval_le k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with h_loc_21456
  have h_le_6454 : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with h_arg_5284
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have twisted_real_part_cosine_bound : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have uniform_point_valuation_bound : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have hme_111 : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.finrank_span_aeval_le k z twisted_real_part_cosine_bound
    have ten_101 : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have h_loc_13304 : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left ten_101 h_lt_213.le)
    calc ‖D.fn k z‖ ≤ C * Y := h_loc_13304
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left hei_109 (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h_le_4605 : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h_loc_5194 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have h_le_2154 : 0 ≤ Real.log (2 + x) := exc_100.le.trans h_loc_5194
  have h_le_2254 : Real.log M ≤ h_loc_19327 * Real.log (2 + x) := by
    have h_le_5587 : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have matrix_submodule_bound := mul_le_mul_of_nonneg_left h_le_4605 (abs_nonneg B)
    have idempotent_1 : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ exc_100]
      exact mul_le_mul_of_nonneg_left h_loc_5194 ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) h_le_5587
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), h_loc_21456, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [h_loc_17518]; linarith
      _ ≤ h_loc_19327 * Real.log (2 + x) := by rw [h_arg_7841, add_mul]; linarith
  have h_loc_1096 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := ComplexZeroEstimates.exists_upper_triangular_factor (D.fn k) c (D.exists_polynomial_of_growth k) hfc
  have hn := ComplexZeroEstimates.analytic_zero_count_bound (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := ComplexZeroEstimates.factored_analytic_zero_estimate (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with h_arg_14139
  have h_ne_zero_861 : 0 ≤ A := add_nonneg h_loc_1096 (mul_nonneg (Nat.cast_nonneg n) h_le_6182)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [h_arg_14139, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 h_ne_zero_861 parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ h_lt_101]; exact hn
  have h_le_2899 : L * Real.log (2 + x) = h_loc_19327 * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (h_loc_23932 * (h_loc_19327 * Real.log (2 + x))) := by
    rw [h_loc_21268]; ring
  have h_mem_588 : 0 ≤ |K| * (h_loc_23932 * (h_loc_19327 * Real.log (2 + x))) := by positivity
  have h_loc_15793 : 0 ≤ h_loc_19327 * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ h_loc_23932 * (h_loc_19327 * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' h_le_6182
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = h_loc_23932 * Real.log M := by rw [h_arg_2858]; ring
      _ ≤ h_loc_23932 * (h_loc_19327 * Real.log (2 + x)) := mul_le_mul_of_nonneg_left h_le_2254 h_le_5757
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ h_loc_19327 * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.differential_condition_on k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have h_loc_24996 : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [h_loc_24996, log_deriv_prod_linear_mul ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) h_ne_zero_861
      _ ≤ |K| * (h_loc_23932 * (h_loc_19327 * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end local_height_control

theorem FiniteComplexExpansion.galois_embedding_estimate (D : FiniteComplexExpansion sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.weighted_norm_mul_le k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, h_lt_325, hL⟩ := local_height_control.exists_chart_denominator_outside_prime D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with h_arg_12545
    have h_loc_4602 : c.re = 2 := by simp [c]
    have h_mem_613 : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_loc_4602
    rw [h_mem_613] at hn hE
    set eta_100 := Real.log (2 + |t + 1 / 2|) with h_arg_12205
    have h_loc_8549 : 0 ≤ eta_100 := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have h_lt_98 : eta_100 ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have exc_101 := abs_nonneg t
      rw [h_arg_12205, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with h_loc_20177
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have h_le_522 : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ Set.Icc t (t + 1), |D.weighted_norm_mul_le k δ u| ≤ ∑ i, P i u + L * eta_100 := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with h_arg_579
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have aev_102 : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have pairing_sub_left : D.fn k s ≠ 0 := D.differential_condition_on k s (by simp [s]; linarith)
      have hle_121 := hE s aev_102 pairing_sub_left
      have twisted_real_part_cosine_bound : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, h_loc_20177]
        ring
      have hw : D.weighted_norm_mul_le k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [FiniteComplexExpansion.weighted_norm_mul_le, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [twisted_real_part_cosine_bound]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * eta_100 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h_le_522 i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans hle_121)
    have h_loc_12438 : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have h_loc_12157 : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      local_height_control.integral_poisson_kernel_le_pi _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.weighted_norm_mul_le k δ s| ≤ ‖∫ s in t..t + 1, |D.weighted_norm_mul_le k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * eta_100) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact exists_ad_nilpotent_eigenvector_of_row_pairings u ⟨hu.1.le, hu.2⟩
          · exact h_loc_12438.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * eta_100 := by
          rw [intervalIntegral.integral_add h_loc_12438 intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * eta_100 := by
          gcongr with i
          exact h_loc_12157 i
      _ = n * Real.pi + L * eta_100 := by simp
      _ ≤ (Real.pi + 1) * (L * eta_100) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 det_eq_weight_two_minor
    set c : ℂ := 2 + (s.im : ℂ) * I with h_arg_12545
    have h_loc_4602 : c.re = 2 := by simp [c]
    have h_mem_613 : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_loc_4602
    rw [h_mem_613] at hn hE
    have aev_102 : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have pairing_sub_left : D.fn k s ≠ 0 := D.differential_condition_on k s (by linarith)
    have hle_121 := hE s aev_102 pairing_sub_left
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set eta_100 := Real.log (2 + |s.im|) with h_arg_12205
    have hlg : 0 ≤ eta_100 := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have h_le_5536 : 0 ≤ L * eta_100 := mul_nonneg h_lt_325 hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * eta_100 + n / δ := (norm_add_le _ _).trans (add_le_add hle_121 hsum)
      _ ≤ L * eta_100 / δ + L * eta_100 / δ := by
          gcongr
          exact le_div_self h_le_5536 hδ hδ1
      _ = 2 * (L * eta_100) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * eta_100 / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le h_le_5536])
            (inv_nonneg.mpr hδ.le)

end ExtendedRiemannHypothesis_1
