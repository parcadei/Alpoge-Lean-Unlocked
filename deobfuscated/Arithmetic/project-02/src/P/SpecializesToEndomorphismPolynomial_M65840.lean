import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Separation.CompletelyRegular
import P.NormalizedLogHeightComp_M44166
import P.AnalyticOnNhdOfDifferentiableOn_M09129
import P.ExistsChartForParameterFiber_M37351

section

open ExplicitBounds_1.arithmetic_error_bound
namespace ArithmeticAnalysis

open MvPolynomial Height Module

theorem valuation_bound_of_polynomial_relation {K κ : Type} [Field K] [Fintype κ] (v : AbsoluteValue K ℝ)
    {P : MvPolynomial (Option κ) K}
    {n : ℕ} (hP : P.IsHomogeneous n) {u : K} {w : κ → K} (h : eval (fun o => o.elim u w) P = 0)
      {b l : ℝ}
    (hb : ∀ d, v (P.coeff d) ≤ b) (hl : 1 ≤ l) (wed_100 : ∀ s ⊆ P.support, ∀ (x : (Option κ →₀ ℕ) →
      K) (r : ℝ), 0 ≤ r →
      (∀ d ∈ s, v (x d) ≤ r) → v (∑ d ∈ s, x d) ≤ l * r) :
    v (P.coeff (Finsupp.single none n)) * v u ≤ l * b * ⨆ i, v (w i) := by
  classical
  set W := ⨆ i, v (w i) with hW
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ W := Real.iSup_nonneg fun i => v.nonneg _
  have hw : ∀ i, v (w i) ≤ W := fun i => Finite.le_ciSup_of_le (f := fun i => v (w i)) i le_rfl
  have exi_122 : 0 ≤ b := (v.nonneg _).trans (hb 0)
  by_cases hc : P.coeff (Finsupp.single none n) = 0
  · rw [hc, map_zero, zero_mul]
    positivity
  rcases le_or_gt (v u) W with hu | hu
  · refine (mul_le_mul (hb _) hu (v.nonneg _) exi_122).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hl
  have threshold_subspace_1 : 0 < v u := eventually_zero_of_wronskian_eq_zero.trans_lt hu
  rw [eval_eq', ← Finset.add_sum_erase _ _ (mem_support_iff.2 hc)] at h
  have e : ∏ o : Option κ, (o.elim u w) ^ (Finsupp.single none n : Option κ →₀ ℕ) o = u ^ n := by
    simp [Fintype.prod_option]
  have := wed_100 _ (Finset.erase_subset (Finsupp.single none n) _)
    (fun d => P.coeff d * ∏ o : Option κ, (o.elim u w) ^ d o) (b * W * v u ^ n / v u) (by
      positivity)
    fun d hd => by
      obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := Finset.mem_erase.1 hd
      have exists_weighted_homogeneous_monic_relation : d none + ∑ i, d (some i) = n := by
        by_contra eva_108
        refine mem_support_iff.1 has_deriv_at_linear_mul_difference (hP.coeff_eq_zero ?_)
        rwa [Finsupp.degree_eq_sum, Fintype.sum_option]
      have hk : ∑ i, d (some i) ≠ 0 := fun hk => exists_normalized_moment_derivative (Finsupp.ext fun o => by
        cases o with
        | none => simpa [hk] using exists_weighted_homogeneous_monic_relation
        | some i => simpa using Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ _))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have h1 : v (∏ i, w i ^ d (some i)) ≤ v u ^ k * W := by
        rw [map_prod]
        refine (Finset.prod_le_prod₀ (g := fun i => W ^ d (some i)) (fun _ _ => v.nonneg _)
          fun i _ => ?_).trans ?_
        · rw [map_pow]
          exact pow_le_pow_left₀ (v.nonneg _) (hw i) _
        · rw [Finset.prod_pow_eq_pow_sum, hk, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ eventually_zero_of_wronskian_eq_zero hu.le _) eventually_zero_of_wronskian_eq_zero
      rw [Fintype.prod_option, map_mul, map_mul, map_pow, ← exists_weighted_homogeneous_monic_relation, hk]
      refine (mul_le_mul (hb d) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        exi_122).trans_eq ?_
      simp only [Option.elim_none, Nat.succ_eq_add_one]
      field_simp
      ring
  rw [eq_neg_of_add_eq_zero_right h, v.map_neg, e, map_mul, map_pow, ← mul_div_assoc,
    le_div_iff₀ threshold_subspace_1] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos threshold_subspace_1 n)
  linarith

theorem homogeneous_absolute_value_bound {K κ J : Type} [Field K] [NumberField K] [Fintype κ]
    [Fintype J]
    {P : J → MvPolynomial (Option κ) K} {n l b B : ℕ} (blo_104 : Fintype.card J ≤ B) (hP : ∀ j,
      (P j).IsHomogeneous n)
    (hn : ∀ j, (P j).coeff (Finsupp.single none n) ≠ 0) (hl : ∀ j, (P j).support.card ≤ l)
    (hb : ∀ (v : AbsoluteValue K ℝ) j d, v ((P j).coeff d) ≤ b ∧ (IsNonarchimedean v →
      v ((P j).coeff d) ≤ 1))
    {u : J → K} {w : κ → K} (h : ∀ j, eval (fun o => o.elim (u j) w) (P j) = 0) :
    logHeight u ≤ logHeight w + (l + b * B : ℕ) * finrank ℚ K := by
  classical
  rcases isEmpty_or_nonempty J with hE | ⟨⟨j₀⟩⟩
  · rw [Subsingleton.elim u 0, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have l1 : 1 ≤ l := (Finset.card_pos.2 ⟨_, mem_support_iff.2 (hn j₀)⟩).trans_le (hl j₀)
  have key : ∀ (v : AbsoluteValue K ℝ) (j : J),
      v ((P j).coeff (Finsupp.single none n)) * v (u j) ≤ l * b * ⨆ i, v (w i) := fun v j =>
    valuation_bound_of_polynomial_relation v (hP j) (h j) (fun d => (hb v j d).1) (by exact_mod_cast l1)
      fun s hs x r tendsto_inv_pow_at_top_zero hx => by
        refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r hx).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card hs).trans (hl j)) tendsto_inv_pow_at_top_zero
  have evr_100 : 1 ≤ b := by
    have := (AbsoluteValue.trivial.pos (hn j₀)).trans_le
      (hb (AbsoluteValue.trivial (S := ℝ)) j₀ _).1
    exact_mod_cast this
  rcases eq_or_ne w 0 with rfl | hw
  · have : u = 0 := funext fun j => by
      have h1 := key AbsoluteValue.trivial j
      simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, mul_zero] at h1
      rw [← map_mul] at h1
      exact (mul_eq_zero.1 ((AbsoluteValue.nonpos_iff _).1 h1)).resolve_left (hn j)
    rw [this, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (by positivity)
  have C0 : ∏ j, (P j).coeff (Finsupp.single none n) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => hn j
  have split : ∀ (v : AbsoluteValue K ℝ) (j : J) (c : ℝ), 1 ≤ c → (∀ i d, v ((P i).coeff d) ≤ c) →
      v (((∏ j, (P j).coeff (Finsupp.single none n)) • u) j) ≤
        c ^ (B - 1) * (v ((P j).coeff (Finsupp.single none n)) * v (u j)) := fun v j c hc H => by
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul,
      map_mul,
      mul_assoc, map_prod]
    refine mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀ (g := fun _ => c)
      (fun _ _ => v.nonneg _) fun i _ => H i _).trans
      ((Finset.prod_const c).trans_le (pow_le_pow_right₀ hc ?_))) (by positivity)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    exact Nat.sub_le_sub_right blo_104 1
  have vector_submodule_of_matrix : 1 ≤ B := (Fintype.card_pos_iff.2 ⟨j₀⟩).trans_le blo_104
  have h_loc_21460 : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have h_loc_22413 : (1 : ℝ) ≤ b := by exact_mod_cast evr_100
  have main := log_height_le_of_place_bounds (x := (∏ j, (P j).coeff (Finsupp.single none n)) • u) hw
    (N := (l : ℝ) * b ^ B) (one_le_mul_of_one_le_of_one_le h_loc_21460 (one_le_pow₀ h_loc_22413))
    (fun v j => by
      refine (split v j b h_loc_22413 fun i d => (hb v i d).1).trans
        ((mul_le_mul_of_nonneg_left (key v j) (by positivity)).trans_eq ?_)
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' vector_submodule_of_matrix
      rw [Nat.add_sub_cancel]
      ring)
    fun v wed_100 j => by
      refine (split v j 1 le_rfl fun i d => (hb v i d).2 wed_100).trans ?_
      simpa using valuation_bound_of_polynomial_relation v (hP j) (h j) (fun d => (hb v j d).2 wed_100) le_rfl
        fun s _ x r tendsto_inv_pow_at_top_zero hx => by
          rcases s.eq_empty_or_nonempty with rfl | hs
          · simpa using tendsto_inv_pow_at_top_zero
          · obtain ⟨d, hd, H⟩ := wed_100.finset_image_add_of_nonempty x hs
            simpa using H.trans (hx d hd)
  rw [logHeight_smul_eq_logHeight _ C0, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at main
  have h1 : Real.log l ≤ l := Real.log_le_self (by positivity)
  have h2 : Real.log b ≤ b := Real.log_le_self (by positivity)
  have h3 : Real.log l + B * Real.log b ≤ (l + b * B : ℕ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have h4 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith

end ArithmeticAnalysis

end

section

open ExplicitBounds_1.AnalyticDifferentials_1
namespace ArithmeticAnalysis

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a b : MvPowerSeries σ ℂ} {F G : (σ → ℂ) → ℂ}

private theorem prod_units_zpow_zero (ξ : σ → ℂ) : prod_units_zpow 0 ξ = 1 := by
  simp [prod_units_zpow]

private theorem prod_units_zpow_add (d e : σ →₀ ℕ) (ξ : σ → ℂ) :
    prod_units_zpow (d + e) ξ = prod_units_zpow d ξ * prod_units_zpow e ξ := by
  simp only [prod_units_zpow, ← exp_add, ← mul_add, ← Finset.sum_add_distrib, Finsupp.add_apply,
    Nat.cast_add, add_mul]

theorem prod_units_zpow_translate (d : σ →₀ ℕ) (ξ : σ → ℂ) (t : ℂ) :
    prod_units_zpow d (fun j => ξ j + t) = prod_units_zpow d ξ * exp (Real.pi * I * t) ^ d.degree := by
  simp only [prod_units_zpow, ← exp_nat_mul, ← exp_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul,
    Finsupp.degree_eq_sum, Nat.cast_sum]
  congr 1
  ring

theorem has_fourier_expansion_2.const (c : ℂ) : has_fourier_expansion_2 H (MvPowerSeries.C c) fun _ => c := by
  classical
  intro ξ _
  have := hasSum_single (f := fun d : σ →₀ ℕ =>
    MvPowerSeries.coeff d (MvPowerSeries.C c) * prod_units_zpow d ξ) 0
    fun d hd => by simp [MvPowerSeries.coeff_C, hd]
  simpa [prod_units_zpow_zero] using this

theorem has_fourier_expansion_2.add (ha : has_fourier_expansion_2 H a F) (hb : has_fourier_expansion_2 H b G) :
    has_fourier_expansion_2 H (a + b) fun ξ => F ξ + G ξ := by
  intro ξ hξ
  simpa only [map_add, add_mul] using (ha ξ hξ).add (hb ξ hξ)

private theorem has_sum_antidiagonal_mul {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A]
    {f g : A → ℂ} {s t : ℂ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * g p.2) (s * t) := by
  have h : Summable fun p : A × A => f p.1 * g p.2 :=
    summable_mul_of_summable_norm (summable_norm_iff.2 hf.summable)
      (summable_norm_iff.2 hg.summable)
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

theorem has_fourier_expansion_2.mul (ha : has_fourier_expansion_2 H a F) (hb : has_fourier_expansion_2 H b G) :
    has_fourier_expansion_2 H (a * b) fun ξ => F ξ * G ξ := by
  classical
  intro ξ hξ
  convert has_sum_antidiagonal_mul (ha ξ hξ) (hb ξ hξ) using 2 with d
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, prod_units_zpow_add]
  ring

theorem has_fourier_expansion_2.aeval {ι : Type} {a : ι → MvPowerSeries σ ℂ} {F : (σ → ℂ) → ι → ℂ}
    (h : ∀ i, has_fourier_expansion_2 H (a i) fun ξ => F ξ i) (P : MvPolynomial ι ℂ) :
    has_fourier_expansion_2 H (aeval a P) fun ξ => eval (F ξ) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using has_fourier_expansion_2.const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

private theorem norm_prod_units_zpow_antitone (d : σ →₀ ℕ) {ξ η : σ → ℂ} (h : ∀ j, (η j).im ≤ (ξ j).im) :
    ‖prod_units_zpow d ξ‖ ≤ ‖prod_units_zpow d η‖ := by
  simp only [prod_units_zpow, norm_exp, Real.exp_le_exp, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, im_sum,
    natCast_re, natCast_im, mul_zero, zero_mul, add_zero, mul_one, sub_zero, zero_sub,
      neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))
    Real.pi_pos.le

theorem has_fourier_expansion_2.analytic_on_nhd_value (ha : has_fourier_expansion_2 H a F) (hH : IsOpen H) :
    AnalyticOnNhd ℂ F H := by
  have h1 : AnalyticOnNhd ℂ (fun ξ => ∑' d, MvPowerSeries.coeff d a * prod_units_zpow d ξ) H := by
    refine analytic_on_tsum_locally_dominated hH (fun d =>
      Differentiable.differentiableOn ?_) fun ξ hξ => ?_
    · unfold prod_units_zpow
      fun_prop
    · have hc : Continuous fun t : ℝ => fun j => ξ j - t * I := by fun_prop
      have hm : ∀ᶠ t : ℝ in nhds 0, (fun j => ξ j - t * I) ∈ H :=
        hc.continuousAt.eventually (hH.mem_nhds (by simpa using hξ))
      obtain ⟨t, ht, t0⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      refine ⟨_, summable_norm_iff.2 (ha _ ht).summable, ?_⟩
      have hx : ∀ᶠ x : σ → ℂ in nhds ξ, ∀ j, (ξ j).im - t < (x j).im :=
        Filter.eventually_all.2 fun j => ContinuousAt.eventually_lt continuousAt_const
          (continuous_im.comp (continuous_apply j)).continuousAt (sub_lt_self _ t0)
      filter_upwards [hx] with x hx d
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_prod_units_zpow_antitone d fun j => by
        simpa using (hx j).le) (norm_nonneg _)
  exact h1.congr hH fun ξ hξ => (ha ξ hξ).tsum_eq

end ArithmeticAnalysis

end

namespace ArithmeticAnalysis

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a : MvPowerSeries σ ℂ} {F : (σ → ℂ) → ℂ}

private theorem integral_integer_exponential (n : ℤ) :
    ∫ t in (0 : ℝ)..2, exp (Real.pi * I * n * t) = if n = 0 then 2 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (Real.pi * I * n : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc, show (Real.pi * I * n * (2 : ℝ) : ℂ) = n * (2 * Real.pi * I) by
      push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

private theorem norm_exp_pi_mul_int_mul_real (n : ℤ) (t : ℝ) : ‖exp (Real.pi * I * n * t)‖ = 1 := by
  rw [show (Real.pi * I * n * t : ℂ) = (Real.pi * n * t : ℝ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

theorem fourier_coeff_sum_norm_le {ι : Type} [Countable ι] {c : ι → ℂ} {n : ι → ℕ} {h : ℝ → ℂ} {m : ℝ}
    (hs : ∀ t : ℝ, HasSum (fun i => c i * exp (Real.pi * I * t) ^ n i) (h t)) (hm : ∀ t,
      ‖h t‖ ≤ m) {k : ℕ}
    {s : Finset ι} (hk : ∀ i, i ∈ s ↔ n i = k) : ‖∑ i ∈ s, c i‖ ≤ m := by
  have hc : Summable fun i => ‖c i‖ := summable_norm_iff.2 (by simpa using (hs 0).summable)
  have h1 (t : ℝ) : ∑' i, c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t) =
      h t * exp (Real.pi * I * (-k : ℤ) * t) := by
    refine HasSum.tsum_eq (((hs t).mul_right _).congr_fun fun i => ?_)
    rw [mul_assoc (c i), ← exp_nat_mul, ← exp_add]
    congr 2
    push_cast
    ring
  have h2 := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2))
    (F := fun i (t : ℝ) => c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t))
    (fun i => (Continuous.integrableOn_Ioc (by fun_prop))) (by
      simp only [norm_mul, norm_exp_pi_mul_int_mul_real, mul_one, MeasureTheory.integral_const, smul_eq_mul]
      exact hc.mul_left _)
  simp only [← intervalIntegral.integral_of_le (zero_le_two (α := ℝ)), h1,
    intervalIntegral.integral_const_mul,
    integral_integer_exponential, sub_eq_zero, Nat.cast_inj] at h2
  have h3 := h2.unique (hasSum_sum_of_ne_finset_zero (s := s) fun i hi => by simp [← hk, hi])
  rw [Finset.sum_congr rfl (g := fun i => c i * 2) fun i hi => by
    rw [ite_eq_left ((hk i).1 hi)], ← Finset.sum_mul] at h3
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2) (C := m)
    (f := fun t : ℝ => h t * exp (Real.pi * I * (-k : ℤ) * t)) fun t _ => by
      rw [norm_mul, norm_exp_pi_mul_int_mul_real, mul_one]
      exact hm t
  rw [h3, norm_mul] at h4
  norm_num at h4
  exact h4

private theorem has_fourier_expansion_2.norm_homogeneous_sum_le (ha : has_fourier_expansion_2 H a F) {ξ : σ → ℂ} {m : ℝ}
    (hm : ∀ t : ℝ, (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) (k : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq k).toFinset,
      MvPowerSeries.coeff d a * prod_units_zpow d ξ‖ ≤ m :=
  fourier_coeff_sum_norm_le (n := fun d : σ →₀ ℕ => d.degree) (k := k)
    (fun t => by simpa only [prod_units_zpow_translate, mul_assoc] using ha _ (hm t).1) (fun t =>
      (hm t).2) (by simp)

private theorem prod_units_zpow_eq_exp_prod (d : σ →₀ ℕ) (ξ : σ → ℂ) :
    prod_units_zpow d ξ = d.prod fun j e => exp (Real.pi * I * ξ j) ^ e := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, prod_units_zpow, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← exp_nat_mul, mul_left_comm]

theorem has_fourier_expansion_2.integral_frame_root_estimate (ha : has_fourier_expansion_2 H a fun _ => 0) (hH : IsOpen H) (eva_108 : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := eva_108
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hH ξ hξ
  ext e
  have h : ∑ d ∈ (Finsupp.finite_of_degree_eq e.degree).toFinset,
    monomial d (MvPowerSeries.coeff d a) =
      (0 : MvPolynomial σ ℂ) := by
    refine funext_set (fun j => (fun t : ℝ => exp (Real.pi * I * (ξ j + t * I))) '' Set.Ioo 0 r)
      (fun j => ?_)
      fun x hx => ?_
    · refine (Set.Ioo_infinite hr).image fun t _ u _ htu => ?_
      simpa [norm_exp, Real.pi_ne_zero] using congrArg norm htu
    · choose t ht hx using fun j => hx j (Set.mem_univ j)
      have hm : (fun j => ξ j + t j * I) ∈ H := hb ((dist_pi_lt_iff hr).2 fun j => by
        simpa [abs_of_pos (ht j).1] using (ht j).2)
      have h0 := ha.norm_homogeneous_sum_le (m := 0) (fun u => ⟨hs _ hm u, norm_zero.le⟩) e.degree
      rw [map_zero, map_sum, ← norm_le_zero_iff]
      simpa only [eval_monomial, prod_units_zpow_eq_exp_prod, ← funext hx] using h0
  simpa [coeff_sum, coeff_monomial] using congrArg (fun P : MvPolynomial σ ℂ => P.coeff e) h

theorem has_fourier_expansion_2.analytic_bound_of_coeff_vanishing (ha : has_fourier_expansion_2 H a F) {k : ℕ}
    (hk : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d a = 0) {ξ : σ →
      ℂ} (hξ : ξ ∈ H) {ε m : ℝ} (hε : 0 < ε)
    (hm : ∀ t : ℂ, t.im = -ε → (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) :
    ‖F ξ‖ ≤ m * Real.exp (-(Real.pi * ε)) ^ k / (1 - Real.exp (-(Real.pi * ε))) := by
  have h1 (n : ℕ) : ∑' d :
    (fun d : σ →₀ ℕ => d.degree) ⁻¹' {n}, MvPowerSeries.coeff d.1 a * prod_units_zpow d.1 ξ =
      ∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset,
        MvPowerSeries.coeff d a * prod_units_zpow d ξ := by
    rw [← Finset.tsum_subtype', Set.Finite.coe_toFinset]
    rfl
  have h2 := (ha ξ hξ).tsum_fiberwise fun d : σ →₀ ℕ => d.degree
  simp only [h1] at h2
  have h3 (n : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset, MvPowerSeries.coeff d a * prod_units_zpow d ξ‖ ≤
      m * Real.exp (-(Real.pi * ε)) ^ n := by
    have h4 := ha.norm_homogeneous_sum_le (ξ := fun j => ξ j + -(ε * I)) (m := m)
      (fun t => by simpa only [add_assoc] using hm (-(ε * I) + t) (by simp)) n
    have h5 (d : σ →₀ ℕ) (hd : d ∈ (Finsupp.finite_of_degree_eq n).toFinset) :
        MvPowerSeries.coeff d a * prod_units_zpow d ξ = MvPowerSeries.coeff d a *
          prod_units_zpow d (fun j => ξ j + -(ε * I)) * exp (Real.pi * I * (ε * I)) ^ n := by
      rw [mul_assoc, ← show d.degree = n by simpa using hd, ← prod_units_zpow_translate]
      simp
    rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, norm_mul, norm_pow, norm_exp]
    simpa using mul_le_mul_of_nonneg_right h4 (pow_nonneg (Real.exp_pos (-(Real.pi * ε))).le n)
  have abv_100 := (hasSum_nat_add_iff' k).2 h2
  rw [Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun d hd => by
    rw [hk d (by simpa [show d.degree = n by simpa using hd] using hn), zero_mul], sub_zero] at abv_100
  refine abv_100.norm_le_of_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hε)))).mul_left _) fun n =>
      (h3 _).trans_eq ?_
  ring

end ArithmeticAnalysis

section

namespace ArithmeticAnalysis

open Complex MvPolynomial

private theorem eval_smul_of_is_homogeneous_fin_two {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (c : ℂ) (p : ι → ℂ) : eval (c • p) P = c ^ k * eval p P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, e]
  ring

private theorem exists_boundary_eval_norm_le {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k)
    (p : ι → ℂ) : ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖p‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  rw [norm_mul, norm_prod, ← e, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  exact norm_le_pi_norm p i

private theorem exp_geometric_tail_le_half {B k : ℕ} (hB : 0 < B) (hk : k ≠ 0) :
    (B : ℝ) ^ k * Real.exp (-(Real.pi * (1 / B))) ^ (B ^ 2 * k + 1) /
      (1 - Real.exp (-(Real.pi * (1 / B)))) ≤
      1 / 2 := by
  have evr_100 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have exi_122 : (0 : ℝ) < B := by linarith
  have pi := Real.pi_gt_three
  set q := Real.exp (-(Real.pi * (1 / B))) with hq
  have q0 : 0 < q := Real.exp_pos _
  have h₁ : q * (Real.pi * (1 / B) + 1) ≤ 1 := by
    calc _ ≤ q * Real.exp (Real.pi * (1 / B)) := by gcongr; exact Real.add_one_le_exp _
      _ = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₂ : q * Real.pi ≤ B * (1 - q) := by
    have : q * Real.pi = B * (q * (Real.pi * (1 / B))) := by field_simp
    rw [this]
    gcongr
    linarith
  have bracket_quadratic_form_le : 0 < 1 - q := pos_of_mul_pos_left (a := 1 - q) (b := B) (by nlinarith) exi_122.le
  have h₃ : B * q ^ (B ^ 2) ≤ 1 / B := by
    have e : q ^ (B ^ 2) = Real.exp (-(Real.pi * B)) := by
      rw [hq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have l : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
    have l₂ : (B : ℝ) * B ≤ Real.exp (Real.pi * B) := by
      calc _ ≤ Real.exp B * Real.exp B := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [e, Real.exp_neg, le_div_iff₀ exi_122, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact l₂
  have h₄ : (B * q ^ (B ^ 2)) ^ k ≤ 1 / B :=
    (pow_le_of_le_one (by positivity) (h₃.trans ((div_le_one exi_122).2 evr_100)) hk).trans h₃
  rw [div_le_iff₀ bracket_quadratic_form_le, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
  calc _ ≤ 1 / B * q := by gcongr
    _ ≤ _ := by
      rw [one_div_mul_eq_div, div_le_iff₀ exi_122]
      nlinarith

namespace System

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

noncomputable def specializes_to_endomorphism_polynomial (s : S) (i : ι) : MvPowerSeries σ ℂ := (X.exists_bound_on_forms s i).choose

theorem endomorphism_polynomial_evaluation (s : S) (i : ι) :
    has_fourier_expansion_2 X.domain (X.specializes_to_endomorphism_polynomial s i) fun ξ => X.value s ξ i :=
  (X.exists_bound_on_forms s i).choose_spec.1

theorem power_series_coeff_bound (s : S) (i : ι) (d : σ →₀ ℕ) :
    ele_100 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (X.specializes_to_endomorphism_polynomial s i)) :=
  (X.exists_bound_on_forms s i).choose_spec.2 d

private theorem value_mem_cone (s : S) {ξ : σ → ℂ} (h : ξ ∈ X.domain) : X.value s ξ ∈ X.con_100 :=
  ⟨s, ξ, h, 1, one_ne_zero, (one_smul _ _).symm⟩

private theorem homogeneous_eval_bound_of_low_coeff_vanishing {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (hk : k ≠ 0)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k → MvPowerSeries.coeff d (aeval (X.specializes_to_endomorphism_polynomial s) P) = 0)
      {m : ℝ}
    (m0 : 0 ≤ m) (hm : ∀ p ∈ X.con_100, ‖eval p P‖ ≤ m * ‖p‖ ^ k) :
    ∀ p ∈ X.con_100, ‖eval p P‖ ≤ m * (1 / 2) * ‖p‖ ^ k := by
  rintro _ ⟨s, ξ, hξ, c, -, rfl⟩
  obtain ⟨s', η, hη, c', -, e⟩ := X.reduce s ξ hξ
  have exi_122 : (0 : ℝ) < B := by exact_mod_cast X.pos
  have key := (has_fourier_expansion_2.aeval (X.endomorphism_polynomial_evaluation s') P).analytic_bound_of_coeff_vanishing (k := B ^ 2 * k + 1)
    (fun d hd => h s' d (Nat.lt_succ_iff.1 hd)) (X.differential_identity hη) (ε := 1 / B)
    (m := m * (B * ‖X.value s' η‖) ^ k) (by positivity) fun t ht => by
      obtain ⟨l₁, l₂⟩ := X.lower η hη t (by rw [ht, neg_div])
      refine ⟨l₁, (hm _ (X.value_mem_cone s' l₁)).trans ?_⟩
      gcongr
      exact l₂ s'
  have local_exponent_sum_sub_correction := exp_geometric_tail_le_half X.pos hk
  have fin : ‖eval (X.value s' η) P‖ ≤ m * (1 / 2) * ‖X.value s' η‖ ^ k := by
    refine key.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left local_exponent_sum_sub_correction m0)
      (by positivity)))
    ring
  rw [e, smul_smul, eval_smul_of_is_homogeneous_fin_two hP, norm_mul, norm_pow, norm_smul, mul_pow,
    mul_left_comm]
  gcongr

theorem hom_103 {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k →
      MvPowerSeries.coeff d (aeval (X.specializes_to_endomorphism_polynomial s) P) = 0) :
    ∀ p ∈ X.con_100, eval p P = 0 := by
  by_cases hk : k = 0
  · rintro _ ⟨s, -⟩
    rw [hk, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    have := h s 0 (by simp)
    rw [hP, aeval_C] at this
    rw [hP, eval_C]
    simpa [MvPowerSeries.algebraMap_apply] using this
  have all (n : ℕ) :
    ∀ p ∈ X.con_100, ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * (1 / 2) ^ n * ‖p‖ ^ k := by
    induction n with
    | zero => simpa using fun p _ => exists_boundary_eval_norm_le hP p
    | succ n ih =>
      simpa only [pow_succ, mul_assoc] using X.homogeneous_eval_bound_of_low_coeff_vanishing hP hk h (by positivity) ih
  intro p hp
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by
    norm_num)).const_mul
    (∑ d ∈ P.support, ‖P.coeff d‖)).mul_const (‖p‖ ^ k)
  simpa using ge_of_tendsto' lim fun n => all n p hp

theorem polynomial_window_estimate (eva_108 : X.con_100.Nonempty) {P : MvPolynomial ι ℂ} (h : ∀ p ∈ X.con_100,
    eval p P = 0) (s : S) :
    aeval (X.specializes_to_endomorphism_polynomial s) P = 0 := by
  obtain ⟨-, -, ξ, hξ, -⟩ := eva_108
  refine has_fourier_expansion_2.integral_frame_root_estimate (fun η hη => ?_) X.isOpen ⟨ξ, hξ⟩ fun η hη t => X.sub_add_mem_lattice_of_weierstrass_eq η hη t (by
    simp)
  simpa only [h _ (X.value_mem_cone s hη)] using has_fourier_expansion_2.aeval (X.endomorphism_polynomial_evaluation s) P η hη

end System

end ArithmeticAnalysis

end
