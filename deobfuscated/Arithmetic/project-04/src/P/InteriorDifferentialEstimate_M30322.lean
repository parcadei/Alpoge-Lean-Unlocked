import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.CompactlySupportedMaps

variable {n : ℕ}

private lemma eq_zero_of_not_mem_tsupport {β : Type} [Zero β] [TopologicalSpace β] {f : Space_1 n → β} {x : Space_1 n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma continuous_mul_of_tsupport_subset {U : Set (Space_1 n)} {ψ φ : Space_1 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma has_compact_support_of_support_subset {f g : Space_1 n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrable_compact_support_mul {U : Set (Space_1 n)} {ψ φ : Space_1 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (h_loc_9247 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (continuous_mul_of_tsupport_subset hU hψ hφ hs).integrable_of_hasCompactSupport h_loc_9247.mul_right

private lemma integral_cutoff_second_derivative {χ v : Space_1 n → ℝ} {U : Set (Space_1 n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (h_loc_7550 : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (wed_100 : ContDiffOn ℝ 2 v U) (u : Space_1 n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := wed_100.fderiv_of_isOpen hU (by norm_num)
  have polynomial_span_condition_holds : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have h_loc_17015 : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (wed_100.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have h_mem_1988 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : Space_1 n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have h_mem_2036 : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (h_mem_1988 x hx)
  have h_mem_1959 : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(h_mem_2036 x hx).fderiv]; rfl
  have h_cont_43 : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have h_cont_112 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (Space_1 n →L[ℝ] ℝ) u).continuous).comp_continuousOn polynomial_span_condition_holds
    exact this.congr fun x hx => h_mem_1959 x hx
  have h_loc_9316 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have h_loc_9567 : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : Space_1 n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have h_loc_5597 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((h_loc_9316.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(h_loc_5597 x).fderiv]; rfl
  have h_cont_48 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp h_loc_9316.continuous
  have h_cont_44 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space_1 n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have h_subset_137 : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := eq_zero_of_not_mem_tsupport (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have h_subset_103 : tsupport f₂ ⊆ tsupport χ := closure_minimal h_subset_137 (isClosed_tsupport χ)
  have h_loc_19843 : HasCompactSupport f₂ := has_compact_support_of_support_subset h_loc_7550 h_subset_137
  have h_loc_2343 : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have h_loc_13312 : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    has_compact_support_of_support_subset h_loc_7550 h_loc_2343
  have h_loc_16165 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal h_loc_2343 (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := wed_100.continuousOn
  have h_cont_89 : ContinuousOn (fun x => fderiv ℝ v x u) U := h_cont_43
  have rational_function_derivation_identity : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_compact_support_mul hU h_cont_48 h_loc_19843 h_cont_43 (h_subset_103.trans hsU))
      (integrable_compact_support_mul hU hχ.continuous h_loc_7550 h_cont_112 hsU)
      (integrable_compact_support_mul hU hχ.continuous h_loc_7550 h_cont_43 hsU)
      (fun x _ => h_loc_9567 x)
      (fun x hx => (h_mem_2036 x (hsU hx)).differentiableAt)
  have rat_func_derivation_identity : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrable_compact_support_mul hU h_cont_44 h_loc_13312 hvc (h_loc_16165.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrable_compact_support_mul hU h_cont_48 h_loc_19843 h_cont_89 (h_subset_103.trans hsU))
      (integrable_compact_support_mul hU h_cont_48 h_loc_19843 hvc (h_subset_103.trans hsU))
      (fun x _ => (h_loc_5597 x).differentiableAt)
      (fun x hx => h_loc_17015 x (hsU (h_subset_103 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [h_mem_1959 x hx]
    · have : χ x = 0 := eq_zero_of_not_mem_tsupport (fun h => hx (hsU h))
      simp [this]
  rw [lhs, rational_function_derivation_identity]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [rat_func_derivation_identity, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem interior_differential_estimate {n : ℕ} (y₀ : Space_1 n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : Space_1 n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ local_differential_value v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (local_differential_value v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have h_loc_7550 : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (Space_1 n) := ball y₀ r₂ with h_arg_1752
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (Space_1 n → ℝ) → Space_1 n → Space_1 n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have trace_bound_of_entry_bounds : ∀ (f : Space_1 n → ℝ) x, local_differential_value f x = ∑ j, (Q f x (drop_nonpos_of_zero_direction j) + Q f x (I • drop_nonpos_of_zero_direction j)) / 4 := by
    intro f x; rfl
  set T : Space_1 n → ℝ := local_differential_value χ with hT
  have h_loc_20861 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have h_cont_12 : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space_1 n →L[ℝ] ℝ) u).continuous).comp h_loc_20861
  have hme_102 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (drop_nonpos_of_zero_direction j) + Q χ x (I • drop_nonpos_of_zero_direction j)) / 4 := funext fun x => trace_bound_of_entry_bounds χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((h_cont_12 _).add (h_cont_12 _)).div_const _
  have adj_101 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, trace_bound_of_entry_bounds]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (adj_101 x h)
  have h_loc_982 : HasCompactSupport T := has_compact_support_of_support_subset h_loc_7550 hTs
  have h_subset_54 : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v wed_100 hb hnn
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (wed_100 x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have h_loc_18077 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have polynomial_span_condition_holds : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space_1 n →L[ℝ] ℝ) u).continuous).comp_continuousOn polynomial_span_condition_holds
  have h_integrable_48 : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrable_compact_support_mul hU hχ.continuous h_loc_7550 (h_loc_18077 u) hsU
  have h_integrable_21 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have finite_family_of_valuation_bound : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := eq_zero_of_not_mem_tsupport
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrable_compact_support_mul hU (h_cont_12 u) (has_compact_support_of_support_subset h_loc_7550 finite_family_of_valuation_bound) hvc
      ((closure_minimal finite_family_of_valuation_bound (isClosed_tsupport χ)).trans hsU)
  have h_loc_4648 : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    integral_cutoff_second_derivative hU hχ h_loc_7550 hsU hvU u
  have h_loc_5233 : (fun x => χ x * local_differential_value v x) =
      fun x => ∑ j, (χ x * Q v x (drop_nonpos_of_zero_direction j) + χ x * Q v x (I • drop_nonpos_of_zero_direction j)) / 4 := by
    funext x; rw [trace_bound_of_entry_bounds, Finset.mul_sum]; congr 1; funext j; ring
  have h_loc_1654 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (drop_nonpos_of_zero_direction j) * v x + Q χ x (I • drop_nonpos_of_zero_direction j) * v x) / 4 := by
    funext x; rw [hT, trace_bound_of_entry_bounds, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * local_differential_value v x) := by
    rw [h_loc_5233]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_48 _).add (h_integrable_48 _)).div_const _
  have h_integrable_39 : Integrable (fun x => T x * v x) := by
    rw [h_loc_1654]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_21 _).add (h_integrable_21 _)).div_const _
  have heq : ∫ x, χ x * local_differential_value v x = ∫ x, T x * v x := by
    have ist_101 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (drop_nonpos_of_zero_direction j) + χ x * Q v x (I • drop_nonpos_of_zero_direction j)) / 4) :=
      fun j _ => ((h_integrable_48 _).add (h_integrable_48 _)).div_const _
    have ite_101 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (drop_nonpos_of_zero_direction j) * v x + Q χ x (I • drop_nonpos_of_zero_direction j) * v x) / 4) :=
      fun j _ => ((h_integrable_21 _).add (h_integrable_21 _)).div_const _
    rw [h_loc_5233, h_loc_1654, integral_finsetSum _ ist_101, integral_finsetSum _ ite_101]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (h_integrable_48 _) (h_integrable_48 _),
      integral_add (h_integrable_21 _) (h_integrable_21 _), h_loc_4648, h_loc_4648]
  have hnn' : ∀ x, 0 ≤ χ x * local_differential_value v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := eq_zero_of_not_mem_tsupport (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono h_integrable_39 ((hme_102.abs.integrable_of_hasCompactSupport h_loc_982.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := adj_101 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (local_differential_value v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * local_differential_value v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * local_differential_value v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * local_differential_value v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul analytic_polynomial_condition_of_special_linear]

end w_arith.Hyperbolic_1.CompactlySupportedMaps
