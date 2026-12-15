import Mathlib
set_option autoImplicit false

open MeasureTheory Metric Set Filter Topology Real
open scoped ContDiff

namespace ProjectiveVarieties_1.ContinuousMeasure_13
variable {n : ℕ}

theorem lintegral_le_of_exceptional_set {A A' S : Set (Fin n → ℂ)} {f g : (Fin n → ℂ) → ℝ} {k d : ℝ} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (sub : A ⊆ A') (com_109 : 0 ≤ k) (h : ∀ x ∈ A, f x ≤ k * g x + d ∧ (x ∉ S → f x ≤ k * g x)) :
    ∫⁻ x in A, ENNReal.ofReal (f x) ≤ ENNReal.ofReal k * (∫⁻ x in A', ENNReal.ofReal (g x)) + ENNReal.ofReal d * volume S := by
  have m : Measurable (S.indicator fun _ => ENNReal.ofReal d) := measurable_const.indicator hS
  refine le_trans (setLIntegral_mono' (g := fun x => ENNReal.ofReal k * ENNReal.ofReal (g x) +
    S.indicator (fun _ => ENNReal.ofReal d) x) hA fun x hx => ?_) ?_
  · rw [← ENNReal.ofReal_mul com_109]
    by_cases e : x ∈ S
    · rw [indicator_of_mem e]
      exact (ENNReal.ofReal_le_ofReal (h x hx).1).trans ENNReal.ofReal_add_le
    · exact (ENNReal.ofReal_le_ofReal ((h x hx).2 e)).trans le_self_add
  · rw [lintegral_add_right _ m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_const hS]
    exact add_le_add (mul_le_mul_right (lintegral_mono_set sub) _) (setLIntegral_le_lintegral _ _)

theorem set_lintegral_le_mul_of_subset {A A' : Set (Fin n → ℂ)} {f g : (Fin n → ℂ) → ℝ} {k : ℝ} (hA : MeasurableSet A) (sub : A ⊆ A') (com_109 : 0 ≤ k)
    (h : ∀ x ∈ A, f x ≤ k * g x) :
    ∫⁻ x in A, ENNReal.ofReal (f x) ≤ ENNReal.ofReal k * ∫⁻ x in A', ENNReal.ofReal (g x) := by
  simpa using lintegral_le_of_exceptional_set (d := 0) hA MeasurableSet.empty sub com_109 fun x hx => ⟨by simpa using h x hx, fun _ => h x hx⟩

theorem integral_bound_of_pointwise_limit {A : Set (Fin n → ℂ)} {F : ℕ → (Fin n → ℂ) → ℝ} {f : (Fin n → ℂ) → ℝ} {B : ENNReal} (hA : MeasurableSet A)
    (c : ∀ i, ContinuousOn (F i) A) (l : ∀ x ∈ A, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (h : ∀ᶠ i in atTop, ∫⁻ x in A, ENNReal.ofReal (F i x) ≤ B) : ∫⁻ x in A, ENNReal.ofReal (f x) ≤ B := by
  refine le_trans (setLIntegral_mono' (g := fun x => liminf (fun i => ENNReal.ofReal (F i x)) atTop) hA fun x hx =>
    (ENNReal.tendsto_ofReal (l x hx)).liminf_eq.ge) ?_
  exact (lintegral_liminf_le' fun i => ((c i).aemeasurable hA).ennreal_ofReal).trans (liminf_le_of_frequently_le' h.frequently)

theorem exists_independent_subfamily_span_eq (C : NNReal) {V V' : ENNReal} (hV : V ≠ ⊤) (hV' : V' ≠ ⊤) (vanish_of_mul_vec_eq_zero : 0 < V') {M κ b : ℝ} (h_ne_zero_319 : 0 < κ)
    (exi_122 : 0 < b) : ∃ l : ℕ, 1 ≤ l ∧
      C * (ENNReal.ofReal (M * exp (-(l * b))) * V) < ENNReal.ofReal (κ * exp (-(l * (b / 2)))) * V' := by
  lift V to NNReal using hV
  lift V' to NNReal using hV'
  have v0 : (0 : ℝ) < V' := by exact_mod_cast vanish_of_mul_vec_eq_zero
  obtain ⟨l, hl⟩ := exists_nat_gt (C * (M * V) / (κ * V' * (b / 2)))
  refine ⟨l + 1, by simp, ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul' V.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul' V'.coe_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hl
  have e : exp (-(((l + 1 : ℕ) : ℝ) * (b / 2))) = exp (-(((l + 1 : ℕ) : ℝ) * b)) * exp (((l + 1 : ℕ) : ℝ) * (b / 2)) := by
    rw [← exp_add]
    congr 1
    ring
  have x : (l : ℝ) * (b / 2) ≤ exp (((l + 1 : ℕ) : ℝ) * (b / 2)) := by
    refine le_trans ?_ (add_one_le_exp _)
    push_cast
    linarith
  have y := mul_le_mul_of_nonneg_left x (mul_pos h_ne_zero_319 v0).le
  have z := mul_lt_mul_of_pos_left (show C * (M * V) < κ * V' * exp (((l + 1 : ℕ) : ℝ) * (b / 2)) by linarith)
    (exp_pos (-(((l + 1 : ℕ) : ℝ) * b)))
  rw [e]
  linarith

theorem low {U : Set (Fin n → ℂ)} {ρ : (Fin n → ℂ) → ℝ} {y : Fin n → ℂ} (hU : IsOpen U) (c : ContinuousOn ρ U) (hy : y ∈ U)
    (h : 0 < ρ y) : ∀ᶠ ξ in 𝓝 y, ξ ∈ U ∧ ρ y / 2 ≤ ρ ξ :=
  Eventually.and (hU.mem_nhds hy) ((c.continuousAt (hU.mem_nhds hy)).eventually (le_mem_nhds (half_lt_self h)))

theorem exists_smooth_cutoff_ball (y : Fin n → ℂ) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) : ∃ g : (Fin n → ℂ) → ℂ,
    (ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ ball y r) ∧ (∀ ξ, ‖g ξ‖ ≤ 1) ∧
      ∀ ξ ∈ ball y (r / 3), g ξ = 1 ∧ fderiv ℝ g ξ = 0 := by
  let f : ContDiffBump y := ⟨r / 3, r / 2, by linarith, by linarith⟩
  have one : ∀ ξ ∈ ball y (r / 3), ((f ξ : ℝ) : ℂ) = 1 := fun ξ h => by
    rw [f.one_of_mem_closedBall (ball_subset_closedBall h), Complex.ofReal_one]
  refine ⟨fun ξ => (f ξ : ℝ), ⟨Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero, ?_⟩, fun ξ => ?_, fun ξ h => ⟨one ξ h, ?_⟩⟩
  · refine (closure_mono (Function.support_comp_subset (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero f)).trans ?_
    exact f.tsupport_eq.le.trans (closedBall_subset_ball (half_lt_self tendsto_inv_pow_at_top_zero))
  · rw [Complex.norm_real, Real.norm_of_nonneg f.nonneg]
    exact f.le_one
  · have : (fun ξ => ((f ξ : ℝ) : ℂ)) =ᶠ[𝓝 ξ] fun _ => 1 := Eventually.mono (isOpen_ball.mem_nhds h) one
    rw [this.fderiv_eq, fderiv_fun_const]
    rfl

theorem antiholomorphic_derivative_norm_sum {g : (Fin n → ℂ) → ℂ} (h : ContDiff ℝ ∞ g) (a : Fin n → Fin n → ℂ) : Continuous fun ξ =>
    ∑ j, ‖(fderiv ℝ g ξ (a j) + Complex.I * fderiv ℝ g ξ (Complex.I • a j)) / 2‖ ^ 2 := by
  have := h.continuous_fderiv (by simp)
  fun_prop

theorem continuous_log_one_add_dist_sq_sum (y : Fin n → ℂ) : Continuous fun ξ : Fin n → ℂ => log (1 + ∑ i, ‖(ξ - y) i‖ ^ 2) :=
  Continuous.log (by fun_prop) fun ξ => by positivity

theorem continuous_log_one_add_norm_sq_sum : Continuous fun ξ : Fin n → ℂ => log (1 + ∑ i, ‖ξ i‖ ^ 2) :=
  Continuous.log (by fun_prop) fun ξ => by positivity

theorem continuous_weighted_polynomial_norm (Δ : MvPolynomial (Fin n) ℂ) (a : ℕ) :
    Continuous fun ξ : Fin n → ℂ => (‖MvPolynomial.eval ξ Δ‖ / (2 + ∑ i, ‖ξ i‖ ^ 2) ^ a) ^ a :=
  ((MvPolynomial.continuous_eval Δ).norm.div (by fun_prop) fun ξ => by positivity).pow a

theorem normalized_eval_pow_pos {Δ : MvPolynomial (Fin n) ℂ} (a : ℕ) {ξ : Fin n → ℂ} (h : MvPolynomial.eval ξ Δ ≠ 0) :
    0 < (‖MvPolynomial.eval ξ Δ‖ / (2 + ∑ i, ‖ξ i‖ ^ 2) ^ a) ^ a := by
  have := norm_pos_iff.2 h
  positivity

theorem nonproportional_of_distinct_unit_residues {y ξ : Fin n → ℂ} {s : ℝ} (s0 : 0 < s) (h : ξ ∉ ball y s) : log (1 + s ^ 2) ≤ log (1 + ∑ i, ‖(ξ - y) i‖ ^ 2) := by
  rw [mem_ball_iff_norm, pi_norm_lt_iff s0, not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact log_le_log (by positivity) (add_le_add_right ((pow_le_pow_left₀ s0.le (not_lt.1 hi) 2).trans
    (Finset.single_le_sum (f := fun i => ‖(ξ - y) i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) 1)

theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]

theorem shift (y ξ : Fin n → ℂ) : log (1 + ∑ i, ‖(ξ - y) i‖ ^ 2) ≤
    log (2 + 2 * ∑ i, ‖y i‖ ^ 2) + log (1 + ∑ i, ‖ξ i‖ ^ 2) ∧ 0 ≤ log (1 + ∑ i, ‖ξ i‖ ^ 2) := by
  have a : 0 ≤ ∑ i, ‖y i‖ ^ 2 := by positivity
  have b : 0 ≤ ∑ i, ‖ξ i‖ ^ 2 := by positivity
  have c : ∑ i, ‖(ξ - y) i‖ ^ 2 ≤ ∑ i, (2 * ‖ξ i‖ ^ 2 + 2 * ‖y i‖ ^ 2) := Finset.sum_le_sum fun i _ => norm_sub_sq_le _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at c
  refine ⟨?_, log_nonneg (by linarith)⟩
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by nlinarith [mul_nonneg a b])

open Classical in
theorem exists_quartic_duplication_matrix {HomogeneousMonomialCircuit : Set (Fin n → ℂ) → ((Fin n → ℂ) → ℂ) → Prop} {DifferentiablePointGerm : ((Fin n → ℂ) × ℂ → ℂ) → Prop}
    {P : Set ((Fin n → ℂ) × ℂ)} {γ L L₀ D : (Fin n → ℂ) → ℝ} {g t : (Fin n → ℂ) → ℂ} {w : ℝ → (Fin n → ℂ) × ℂ → ℝ}
    {U : Set (Fin n → ℂ)} {y : Fin n → ℂ} {r c b A : ℝ} {C : NNReal}
    (hS : ∀ U t, HomogeneousMonomialCircuit U t → IsOpen U ∧ (∀ ξ ∈ U, (ξ, t ξ) ∈ P ∧ 0 < γ ξ) ∧
      (∀ ε > 0, ContinuousOn (fun ξ => w ε (ξ, t ξ)) U) ∧ ∀ h, DifferentiablePointGerm h → ContinuousOn (fun ξ => h (ξ, t ξ)) U)
    (h_arg_6354 : Continuous γ) (CompatibleTorsionAction : Continuous L) (h_arg_7858 : Continuous L₀) (Dc : Continuous D) (sh : HomogeneousMonomialCircuit U t) (hy : y ∈ U)
    (transport_cartan_weight : ∀ ε > 0, ∀ ε' ≥ ε, ∀ q, w ε q ≤ w ε' q) (wl : ∀ ε, ∀ ξ ∈ ball y r, c ≤ w ε (ξ, t ξ))
    (hg : ∀ ξ, ‖g ξ‖ ≤ 1 ∧ (ξ ∉ ball y r → g ξ = 0)) (g1 : ∀ᶠ ξ in 𝓝 y, g ξ = 1) (exi_122 : 0 < b)
    (hD : ∀ ξ, D ξ = 0 ∨ b ≤ L ξ) (residue_index_2 : L y = 0) (hL : ∀ ξ, L ξ ≤ A + L₀ ξ ∧ 0 ≤ L₀ ξ)
    (solve : ∀ ε > 0, ∀ l : ℝ, 1 ≤ l → ∃ h, DifferentiablePointGerm h ∧ ∀ U' t', HomogeneousMonomialCircuit U' t' → ∫⁻ ξ in U', ENNReal.ofReal
      (γ ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2 * exp (-(w ε (ξ, t' ξ) + l * L ξ))) ≤
        C * ∫⁻ ξ in ball y r, ENNReal.ofReal (D ξ * exp (-(w ε (ξ, t ξ) + l * L ξ))))
    (modular_condition : ∀ h : ℕ → (Fin n → ℂ) × ℂ → ℂ, (∀ i, DifferentiablePointGerm (h i)) → (∀ U t, HomogeneousMonomialCircuit U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i,
      ∫⁻ ξ in ball y r, ENNReal.ofReal (‖h i (ξ, t ξ)‖ ^ 2 * exp (-0)) ≤ B) → ∃ (f : (Fin n → ℂ) × ℂ → ℂ) (σ : ℕ → ℕ),
        StrictMono σ ∧ DifferentiablePointGerm f ∧ ∀ q ∈ P, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))) :
    ∃ (l : ℕ) (h : (Fin n → ℂ) × ℂ → ℂ) (B : NNReal), DifferentiablePointGerm h ∧ (∃ q ∈ P, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, HomogeneousMonomialCircuit U t →
      ∫⁻ ξ in U, ENNReal.ofReal (γ ξ * ‖h (ξ, t ξ)‖ ^ 2 * exp (-(w ε (ξ, t ξ) + l * L₀ ξ))) ≤ B := by
  obtain ⟨Γ, hΓ⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn h_arg_6354.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn Dc.continuousOn
  obtain ⟨o, pt, exists_bounded_analytic_order, hc⟩ := hS U t sh
  have h_ne_zero_319 : 0 < γ y * exp (-w 1 (y, t y)) := mul_pos (pt y hy).2 (exp_pos _)
  obtain ⟨s, s0, hs⟩ := Metric.eventually_nhds_iff_ball.1 ((low (ρ := fun ξ => γ ξ * exp (-w 1 (ξ, t ξ))) o
    (h_arg_6354.continuousOn.mul (exists_bounded_analytic_order 1 one_pos).neg.rexp) hy h_ne_zero_319).and
      (g1.and (CompatibleTorsionAction.continuousAt.eventually (ge_mem_nhds (show L y < b / 2 by linarith)))))
  obtain ⟨l, l1, hl⟩ := exists_independent_subfamily_span_eq C (V := volume (ball y r)) (V' := volume (ball y s)) measure_ball_lt_top.ne
    measure_ball_lt_top.ne (measure_ball_pos _ _ s0) (M := M * exp (-c)) (half_pos h_ne_zero_319) exi_122
  have analytic_at_of_local_condition : (0 : ℝ) ≤ l := l.cast_nonneg
  have f670928 : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
  have e1 : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ 1 := fun i => by
    rw [div_le_one (by positivity)]
    linarith [i.cast_nonneg (α := ℝ)]
  choose h integral_of_derivation_valuation_bounds norm_sq_mul_pow_le_sum_of_squares using fun i : ℕ => solve _ (f670928 i) l (by exact_mod_cast l1)
  obtain ⟨R, hR⟩ : ∃ R, R = C * (ENNReal.ofReal (M * exp (-c) * exp (-(l * b))) * volume (ball y r)) := ⟨_, rfl⟩
  have h_loc_15100 := fun i U' t' s' => (norm_sq_mul_pow_le_sum_of_squares i U' t' s').trans (show _ ≤ R by
    rw [hR, ← setLIntegral_const]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun ξ hξ => ENNReal.ofReal_le_ofReal ?_) _
    have m := hM ξ (ball_subset_closedBall hξ)
    have m0 : 0 ≤ M := (norm_nonneg _).trans m
    rcases hD ξ with z | z
    · rw [z, zero_mul]
      positivity
    · rw [mul_assoc, ← exp_add]
      refine mul_le_mul ((le_abs_self _).trans m) (exp_le_exp.2 ?_) (exp_pos _).le m0
      linarith [wl (1 / ((i : ℝ) + 1)) ξ hξ, mul_le_mul_of_nonneg_left z analytic_at_of_local_condition])
  rw [← hR] at hl
  obtain ⟨B, hB⟩ : ∃ B : NNReal, ENNReal.ofReal (2 * exp (l * A)) * R +
      ENNReal.ofReal (2 * (Γ * exp (-c))) * volume (ball y r) = B :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hl.ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)).symm⟩
  have up : ∀ (i : ℕ) (ε : ℝ), 1 / ((i : ℝ) + 1) ≤ ε → ∀ U' t', HomogeneousMonomialCircuit U' t' →
      ∫⁻ ξ in U', ENNReal.ofReal (γ ξ * ‖h i (ξ, t' ξ)‖ ^ 2 * exp (-(w ε (ξ, t' ξ) + l * L₀ ξ))) ≤ B := by
    intro i ε hε U' t' s'
    rw [← hB]
    refine le_trans (lintegral_le_of_exceptional_set (hS _ _ s').1.measurableSet measurableSet_ball subset_rfl (by positivity) fun ξ hξ => ?_)
      (add_le_add_left (mul_le_mul_right (h_loc_15100 i U' t' s') _) _)
    have h_ne_zero_397 := ((hS _ _ s').2.1 ξ hξ).2
    have x : exp (-(w ε (ξ, t' ξ) + l * L₀ ξ)) ≤ exp (l * A) * exp (-(w (1 / ((i : ℝ) + 1)) (ξ, t' ξ) + l * L ξ)) := by
      rw [← exp_add, exp_le_exp]
      linarith [transport_cartan_weight _ (f670928 i) ε hε (ξ, t' ξ), mul_le_mul_of_nonneg_left (hL ξ).1 analytic_at_of_local_condition]
    have q := norm_sub_sq_le (if t' ξ = t ξ then g ξ else 0) ((if t' ξ = t ξ then g ξ else 0) - h i (ξ, t' ξ))
    rw [sub_sub_cancel] at q
    have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left q (mul_pos h_ne_zero_397 (exp_pos (-(w ε (ξ, t' ξ) + l * L₀ ξ)))).le
    have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left x
      (mul_nonneg h_ne_zero_397.le (sq_nonneg ‖(if t' ξ = t ξ then g ξ else 0) - h i (ξ, t' ξ)‖))
    have q0 : ξ ∉ ball y r → ‖(if t' ξ = t ξ then g ξ else 0)‖ ^ 2 = 0 := fun e => by simp [(hg ξ).2 e]
    refine ⟨?_, fun e => by rw [q0 e] at bracket_quadratic_form_le; linarith⟩
    by_cases e : ξ ∈ ball y r ∧ t' ξ = t ξ
    · have u : γ ξ * exp (-(w ε (ξ, t' ξ) + l * L₀ ξ)) * ‖(if t' ξ = t ξ then g ξ else 0)‖ ^ 2 ≤ Γ * exp (-c) := by
        have m := hΓ ξ (ball_subset_closedBall e.1)
        rw [if_pos e.2, e.2]
        refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hg ξ).1)).trans
          (mul_le_mul ((le_abs_self _).trans m) (exp_le_exp.2 ?_) (exp_pos _).le ((norm_nonneg _).trans m))
        linarith [wl ε ξ e.1, mul_nonneg analytic_at_of_local_condition (hL ξ).2]
      linarith
    · have u : ‖(if t' ξ = t ξ then g ξ else 0)‖ ^ 2 = 0 := by
        by_cases k : t' ξ = t ξ
        · exact q0 fun m => e ⟨m, k⟩
        · simp [k]
      have : y ∈ ball y r := by_contra fun m => one_ne_zero ((g1.self_of_nhds).symm.trans ((hg y).2 m))
      have : 0 ≤ Γ * exp (-c) := mul_nonneg ((norm_nonneg _).trans (hΓ y (ball_subset_closedBall this))) (exp_pos _).le
      rw [u] at bracket_quadratic_form_le
      linarith
  have aeval_tower_eq_eval_map : ∀ U' t', HomogeneousMonomialCircuit U' t' → ∀ ε > 0, ContinuousOn (fun ξ => exp (-(w ε (ξ, t' ξ) + l * L₀ ξ))) U' := fun U' t' s' ε hε =>
    (((hS _ _ s').2.2.1 ε hε).add (h_arg_7858.const_mul _).continuousOn).neg.rexp
  obtain ⟨f, σ, hσ, hf, lim⟩ := modular_condition h integral_of_derivation_valuation_bounds fun U' t' s' y' hy' => by
    have com_109 : 0 < γ y' * exp (-(w 1 (y', t' y') + l * L₀ y')) := mul_pos ((hS _ _ s').2.1 y' hy').2 (exp_pos _)
    obtain ⟨ρ, family_projection_1, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (low (ρ := fun ξ => γ ξ * exp (-(w 1 (ξ, t' ξ) + l * L₀ ξ)))
      (hS _ _ s').1 (h_arg_6354.continuousOn.mul (aeval_tower_eq_eval_map _ _ s' 1 one_pos)) hy' com_109)
    refine ⟨ρ, family_projection_1, (γ y' * exp (-(w 1 (y', t' y') + l * L₀ y')) / 2)⁻¹.toNNReal * B, fun i => ?_⟩
    refine le_trans (set_lintegral_le_mul_of_subset measurableSet_ball (fun ξ m => (hρ ξ m).1) (inv_pos.2 (half_pos com_109)).le fun ξ m => ?_)
      (mul_le_mul_right (up i 1 (e1 i) U' t' s') _)
    rw [neg_zero, exp_zero, mul_one, le_inv_mul_iff₀ (half_pos com_109), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hρ ξ m).2 (sq_nonneg _)
  refine ⟨l, f, B, hf, by_contra fun z => not_le.2 hl ?_, fun ε hε U' t' s' => integral_bound_of_pointwise_limit
    (F := fun i ξ => γ ξ * ‖h (σ i) (ξ, t' ξ)‖ ^ 2 * exp (-(w ε (ξ, t' ξ) + l * L₀ ξ))) (hS _ _ s').1.measurableSet
    (fun i => (h_arg_6354.continuousOn.mul (((hS _ _ s').2.2.2 _ (integral_of_derivation_valuation_bounds _)).norm.pow 2)).mul (aeval_tower_eq_eval_map _ _ s' ε hε))
    (fun ξ m => (((lim _ ((hS _ _ s').2.1 ξ m).1).norm.pow 2).const_mul _).mul_const _) ?_⟩
  · rw [← setLIntegral_const]
    refine integral_bound_of_pointwise_limit (F := fun i ξ => γ y * exp (-w 1 (y, t y)) / 2 * exp (-(l * (b / 2))) * ‖1 - h (σ i) (ξ, t ξ)‖ ^ 2)
      measurableSet_ball (fun i => continuousOn_const.mul ((continuousOn_const.sub
        ((hc _ (integral_of_derivation_valuation_bounds _)).mono fun ξ m => (hs ξ m).1.1)).norm.pow 2)) (fun ξ m => ?_) (Eventually.of_forall fun i => ?_)
    · have p := (pt ξ (hs ξ m).1.1).1
      have pair_eq_code_of_equality : f (ξ, t ξ) = 0 := by_contra fun k => z ⟨_, p, k⟩
      have := (((lim _ p).const_sub 1).norm.pow 2).const_mul (γ y * exp (-w 1 (y, t y)) / 2 * exp (-(l * (b / 2))))
      rwa [pair_eq_code_of_equality, sub_zero, norm_one, one_pow, mul_one] at this
    · refine le_trans (le_trans (setLIntegral_mono' measurableSet_ball fun ξ m => ENNReal.ofReal_le_ofReal ?_)
        (lintegral_mono_set fun ξ m => (hs ξ m).1.1)) (h_loc_15100 (σ i) U t sh)
      rw [if_pos rfl, (hs ξ m).2.1, mul_right_comm (γ ξ)]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hs ξ m).1.2 (exp_pos _).le).trans ?_) (sq_nonneg _)
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (pt ξ (hs ξ m).1.1).2.le
      linarith [transport_cartan_weight _ (f670928 (σ i)) 1 (e1 _) (ξ, t ξ), mul_le_mul_of_nonneg_left (hs ξ m).2.2 analytic_at_of_local_condition]
  · exact (hσ.tendsto_atTop.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hε))).mono fun i m => up _ ε m U' t' s'

theorem exists_bounded_analytic_order {U : Set (Fin n → ℂ)} {W : (Fin n → ℂ) → ℝ} (h : ContinuousOn W U) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun ξ => m * log (max (W ξ) ε)) U :=
  continuousOn_const.mul ((h.sup continuousOn_const).log fun _ _ => (lt_max_of_lt_right hε).ne')

end ProjectiveVarieties_1.ContinuousMeasure_13
