module
public import P.AnalyticAtComplexFactor_M57563
public import P.AnalyticFactorMobius_M64149

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

private theorem analytic_factor_mul_q_tendsto_one {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ complex_analytic_factor (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  tendsto_j_mul_q.comp (tendsto_comap_iff.mpr hg)

private theorem tendsto_im_scaled_shift {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem eventually_shifted_j_ne {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (exists_compatible_local_transform : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      complex_analytic_factor ((y * I + k) / p) ≠ complex_analytic_factor ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have h_loc_17721 : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have matrix_comparison_of_local_data : (0 : ℤ) ≤ k := by positivity
    have hlo_200 : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with form_nonneg_of_mem | form_nonneg_of_mem | form_nonneg_of_mem
    · nlinarith
    · subst form_nonneg_of_mem
      simp only [zero_mul, sub_eq_zero] at h3
      exact exists_compatible_local_transform (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (analytic_factor_mul_q_tendsto_one (tendsto_im_scaled_shift hp0 k)).sub
    ((analytic_factor_mul_q_tendsto_one (tendsto_im_scaled_shift hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have h_loc_14336 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm h_loc_17721)
  filter_upwards [hF.eventually (eventually_ne_nhds h_loc_14336)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem eventually_dilated_j_ne_shifted {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, complex_analytic_factor (p * (y * I)) ≠ complex_analytic_factor ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have h_loc_18163 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have h_lt_535 : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with h_loc_18331
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [h_loc_18331, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg h_lt_535)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [h_loc_18331]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (analytic_factor_mul_q_tendsto_one hinf).sub
    ((analytic_factor_mul_q_tendsto_one (tendsto_im_scaled_shift hp0 k)).mul hR)
  have hlo_156 : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds hlo_156)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem tendsto_norm_j_at_im_infty :
    Tendsto (fun y : ℝ ↦ ‖complex_analytic_factor (y * I)‖) atTop atTop := by
  have has_fderiv_at_im_of_has_deriv_at : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (analytic_factor_mul_q_tendsto_one has_fderiv_at_im_of_has_deriv_at).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖complex_analytic_factor (y * I)‖ =
      ‖complex_analytic_factor (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
        Real.exp (2 * Real.pi * y) := by
    intro y
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    have : (2 * Real.pi * I * (y * I)).re + 2 * Real.pi * y = 0 := by
      simp
    rw [this, Real.exp_zero, mul_one]
  simp_rw [e]
  exact hT.pos_mul_atTop one_pos
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))

open MvPolynomial in
private theorem eq_zero_of_many_fiber_roots {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have exists_weighted_homogeneous_monic_relation : B.natDegree ≤ p := by
    have hei_103 := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at hei_103
    rw [hB, natDegree_finSuccEquiv, hA', hei_103]
    exact hA
  have exi_115 : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have wed_100 : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [wed_100]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v wed_100
    have height_cons_one_le_sum : v 0 ∈ S := wed_100 0 (Set.mem_univ _)
    obtain ⟨f, hf, scaled_root_bound⟩ := h (v 0) height_cons_one_le_sum
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [exi_115]
        exact scaled_root_bound i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans exists_weighted_homogeneous_monic_relation) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have h_ne_zero_861 : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h_ne_zero_861)

private theorem mobius_denominator_ne_zero_2 {a b c d : ℤ} (dif_105 : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at dif_105

private theorem mobius_im_pos_1 {a b c d : ℤ} (dif_105 : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (mobius_transform a b c d τ).im := by
  have hw := mobius_denominator_ne_zero_2 dif_105.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (mobius_transform a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [mobius_transform, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast dif_105) hτ) hn

private theorem analytic_at_mobius_transform {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (mobius_transform a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem analytic_at_mv_polynomial_eval_1 {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun τ ↦ MvPolynomial.eval ![f τ, g τ] A) z := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    · simpa using hf
    · simpa using hg

private theorem mobius_transform_comp {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    mobius_transform a b c d (mobius_transform x y z w τ) =
      mobius_transform (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [mobius_transform]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem analytic_factor_periodic (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    complex_analytic_factor (τ + k) = complex_analytic_factor τ := by
  have := analytic_factor_mobius (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [mobius_transform] using this

private theorem neg_inv_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [mobius_transform] using mobius_im_pos_1 (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem analytic_factor_inversion {τ : ℂ} (hτ : 0 < τ.im) :
    complex_analytic_factor (-1 / τ) = complex_analytic_factor τ := by
  have := analytic_factor_mobius (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [mobius_transform] using this

private theorem im_nat_mul_pos {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem im_div_nat_pos {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem j_relation_of_eventually {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (dif_105 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (h_loc_6163 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [dif_105]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ analytic_at_mv_polynomial_eval_1 (analytic_at_complex_factor hτ)
      ((analytic_at_complex_factor (mobius_im_pos_1 hdet' hτ)).comp
        (analytic_at_mobius_transform (mobius_denominator_ne_zero_2 hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h_loc_6163 h hτ

private theorem j_relation_prime_reduction {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (dif_105 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at dif_105
    simp at dif_105
    exact hp.ne_zero (by exact_mod_cast dif_105.symm)
  set adjoin_image_eq_top_of_base_change := Int.gcd c d with hgn
  have h_lt_593 : 0 < adjoin_image_eq_top_of_base_change := Int.gcd_pos_iff.mpr hcd
  have h_loc_9115 : (adjoin_image_eq_top_of_base_change : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (adjoin_image_eq_top_of_base_change : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (adjoin_image_eq_top_of_base_change : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (adjoin_image_eq_top_of_base_change : ℤ) ≠ 0 := by exact_mod_cast h_lt_593.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (adjoin_image_eq_top_of_base_change : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (adjoin_image_eq_top_of_base_change * c') * Int.gcdA c d + (adjoin_image_eq_top_of_base_change * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = adjoin_image_eq_top_of_base_change := h_loc_9115.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have h_loc_3217 : α * adjoin_image_eq_top_of_base_change = p := by rw [← dif_105, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor ((α * τ + β) / adjoin_image_eq_top_of_base_change)] A = 0 := by
    intro τ hτ
    have h_lt_93 : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := mobius_im_pos_1 h_lt_93 hτ
    have h1 := h _ hσ
    rw [analytic_factor_mobius hγ hτ,
      mobius_transform_comp (mobius_denominator_ne_zero_2 h_lt_93.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = adjoin_image_eq_top_of_base_change := h_loc_9115.symm
    rw [e1, e2] at h1
    have spe_100 : mobius_transform (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 adjoin_image_eq_top_of_base_change τ =
        (α * τ + β) / adjoin_image_eq_top_of_base_change := by
      simp only [mobius_transform, hα, hβ]
      push_cast
      ring
    rwa [spe_100] at h1
  have hdvd : adjoin_image_eq_top_of_base_change ∣ p := by
    have : (adjoin_image_eq_top_of_base_change : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← h_loc_3217]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd adjoin_image_eq_top_of_base_change hdvd with h1 | h1
  · left
    intro τ hτ
    have h_analytic_3 : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using h_loc_3217
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, h_analytic_3] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [analytic_factor_periodic β (im_nat_mul_pos hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using h_loc_3217
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, analytic_factor_periodic (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem j_relation_mul_of_div {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (neg_inv_im_pos hτ)
  have hpτ := im_nat_mul_pos hp0 hτ
  have eva_108 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [analytic_factor_inversion hτ, e, analytic_factor_inversion hpτ] at h1
  exact h1

private theorem j_relation_div_of_mul {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (neg_inv_im_pos hτ)
  have h_loc_13876 := im_div_nat_pos hp0 hτ
  have eva_108 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [analytic_factor_inversion hτ, e, analytic_factor_inversion h_loc_13876] at h1
  exact h1

theorem modular_relation_of_local_vanishing {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (dif_105 : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (h_loc_6163 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have szp_100 := j_relation_of_eventually hp0 dif_105 h_loc_6163 h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (p * τ)] A = 0 := by
    rcases j_relation_prime_reduction hp dif_105 szp_100 with h1 | h1
    · exact h1
    · exact j_relation_mul_of_div hp0 h1
  have height_ratio_le := j_relation_div_of_mul hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have h_loc_11977 : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := height_ratio_le _ h_loc_11977
    rw [analytic_factor_periodic k hτ] at this
    simpa using this
  have exi_115 : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → complex_analytic_factor ((y * I + (k : ℕ)) / p) ≠
        complex_analytic_factor ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, complex_analytic_factor (p * (y * I)) ≠ complex_analytic_factor ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ eventually_dilated_j_ne_shifted hp.two_le k))
    by_cases exists_compatible_local_transform : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd exists_compatible_local_transform h
    · exact (eventually_shifted_j_ne hp0 k.2 l.2 (fun h ↦ exists_compatible_local_transform (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp exi_115
  have hS : ((fun y : ℝ ↦ complex_analytic_factor (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((tendsto_norm_j_at_im_infty.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply eq_zero_of_many_fiber_roots hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, exists_compatible_local_transform, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (complex_analytic_factor (p * (y * I)))
    (fun k : Fin p ↦ complex_analytic_factor ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l h_le_1483 ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra eva_108
      exact exists_compatible_local_transform k l eva_108 h_le_1483
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end Corollaries_1
