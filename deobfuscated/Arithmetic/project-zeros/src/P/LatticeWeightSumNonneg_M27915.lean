module

public import P.WeightedNormMulLe_M04716
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace OrbitNormSum

noncomputable def lattice_weight_sum (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖truncated_transform_integrand T (F τ) t‖ ^ 2

theorem lattice_weight_sum_nonneg_1 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ lattice_weight_sum T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem interval_integrable_mul_cexp {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem norm_mul_exp_imaginary (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem truncated_integrand_add {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    truncated_transform_integrand T (F + H) t = truncated_transform_integrand T F t + truncated_transform_integrand T H t := by
  unfold truncated_transform_integrand
  rw [← intervalIntegral.integral_add (interval_integrable_mul_cexp hF t)
    (interval_integrable_mul_cexp hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem continuous_truncated_transform {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (truncated_transform_integrand T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (interval_integrable_mul_cexp hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (norm_mul_exp_imaginary F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem continuous_lattice_weight_sum {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (lattice_weight_sum T F) := by
  show Continuous fun t => ∑ τ : G, ‖truncated_transform_integrand T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((continuous_truncated_transform (hF τ)).norm.pow 2)

theorem lattice_weight_sum_add_le {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : lattice_weight_sum T (P + Q) t ≤ 2 * lattice_weight_sum T P t + 2 * lattice_weight_sum T Q t := by
  unfold lattice_weight_sum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : truncated_transform_integrand T ((P + Q) τ) t = truncated_transform_integrand T (P τ) t + truncated_transform_integrand T (Q τ) t :=
    truncated_integrand_add (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (truncated_transform_integrand T (P τ) t) (truncated_transform_integrand T (Q τ) t)
  have h2 := norm_nonneg (truncated_transform_integrand T (P τ) t + truncated_transform_integrand T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖truncated_transform_integrand T (P τ) t‖ - ‖truncated_transform_integrand T (Q τ) t‖)]

theorem convolution_pairing_le (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem measurable_weighted_norm (D : FiniteComplexExpansion sh) (k : D.idx) (δ : ℝ) : Measurable (D.weighted_norm_mul_le k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.exists_polynomial_of_growth k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem continuous_dual_list_criterion (D : FiniteComplexExpansion sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.conjugate_dual_list_criterion T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, truncated_transform_integrand T (F (σ * τ)) t * starRingEnd ℂ (truncated_transform_integrand T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (continuous_truncated_transform (hF _)).mul (Complex.continuous_conj.comp (continuous_truncated_transform (hH τ))))

theorem norm_le_lattice_weight_product (D : FiniteComplexExpansion sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.conjugate_dual_list_criterion T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T H t)) :=
  convolution_pairing_le (fun σ => D.coef σ k) (fun τ => truncated_transform_integrand T (F τ) t)
    (fun τ => truncated_transform_integrand T (H τ) t)

theorem dual_pairing_add_sub (D : FiniteComplexExpansion sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.conjugate_dual_list_criterion T k (F + P) (F + P) t - D.conjugate_dual_list_criterion T k F F t =
      D.conjugate_dual_list_criterion T k F P t + D.conjugate_dual_list_criterion T k P F t + D.conjugate_dual_list_criterion T k P P t := by
  have e : ∀ τ, truncated_transform_integrand T ((F + P) τ) t = truncated_transform_integrand T (F τ) t + truncated_transform_integrand T (P τ) t :=
    fun τ => truncated_integrand_add (hF τ) (hP τ) t
  simp only [FiniteComplexExpansion.conjugate_dual_list_criterion, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurable_norm_mul_lattice_sum (D : FiniteComplexExpansion sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t :=
  (continuous_abs.measurable.comp (measurable_weighted_norm D k δ)).mul (continuous_lattice_weight_sum hF).measurable

theorem lintegral_weight_ne_top (D : FiniteComplexExpansion sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.expansion_error_measure T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrable_weight_mul_lattice_sum (D : FiniteComplexExpansion sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.expansion_error_measure T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t :=
  ⟨(measurable_norm_mul_lattice_sum D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _))).2
      (lt_top_iff_ne_top.2 (lintegral_weight_ne_top D h k))⟩

theorem error_measure_to_real (D : FiniteComplexExpansion sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.expansion_error_measure T δ F ≠ ⊤) :
    (D.expansion_error_measure T δ F).toReal = ∑ k, ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => lintegral_weight_ne_top D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _))
    (measurable_norm_mul_lattice_sum D k δ hF).aestronglyMeasurable).symm

theorem integrable_weight_mul_pairing (D : FiniteComplexExpansion sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.expansion_error_measure T δ F ≠ ⊤) :
    Integrable fun t => D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k F F t).re := by
  refine Integrable.mono' ((integrable_weight_mul_lattice_sum D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((measurable_weighted_norm D k δ).mul
      (Complex.measurable_re.comp (continuous_dual_list_criterion D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := norm_le_lattice_weight_product D T k F F t
    rw [Real.mul_self_sqrt (lattice_weight_sum_nonneg_1 _ _ _)] at h1
    calc |D.weighted_norm_mul_le k δ t| * |(D.conjugate_dual_list_criterion T k F F t).re|
        ≤ |D.weighted_norm_mul_le k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * lattice_weight_sum T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) := by ring

theorem integrable_dual_pairing_error (D : FiniteComplexExpansion sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_loc_12230 : D.expansion_error_measure T δ F ≠ ⊤) (h_loc_8148 : D.expansion_error_measure T δ P ≠ ⊤) :
    Integrable fun t => |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t)) := by
  refine Integrable.mono' ((integrable_weight_mul_lattice_sum D hF h_loc_12230 k).add (integrable_weight_mul_lattice_sum D hP h_loc_8148 k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (measurable_weighted_norm D k δ)).mul
      ((continuous_lattice_weight_sum hF).sqrt.mul (continuous_lattice_weight_sum hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))‖ ≤
      |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t + |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t
    have a := Real.sqrt_nonneg (lattice_weight_sum T F t)
    have b := Real.sqrt_nonneg (lattice_weight_sum T P t)
    have ha := Real.mul_self_sqrt (lattice_weight_sum_nonneg_1 T F t)
    have hb := Real.mul_self_sqrt (lattice_weight_sum_nonneg_1 T P t)
    have hw := abs_nonneg (D.weighted_norm_mul_le k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(lattice_weight_sum T F t) * √(lattice_weight_sum T P t) ≤ lattice_weight_sum T F t + lattice_weight_sum T P t := by
      nlinarith [sq_nonneg (√(lattice_weight_sum T F t) - √(lattice_weight_sum T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem weighted_pairing_diff_bound (D : FiniteComplexExpansion sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k (F + P) (F + P) t).re -
        D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))) +
        |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) := by
  rw [← mul_sub, ← Complex.sub_re, dual_pairing_add_sub D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := norm_le_lattice_weight_product D T k F P t
  have h2 := norm_le_lattice_weight_product D T k P F t
  have h3 := norm_le_lattice_weight_product D T k P P t
  have h_loc_18133 : √(lattice_weight_sum T P t) * √(lattice_weight_sum T P t) = lattice_weight_sum T P t :=
    Real.mul_self_sqrt (lattice_weight_sum_nonneg_1 _ _ _)
  have twisted_real_part_cosine_bound : |(D.conjugate_dual_list_criterion T k F P t + D.conjugate_dual_list_criterion T k P F t + D.conjugate_dual_list_criterion T k P P t).re| ≤
      ‖D.conjugate_dual_list_criterion T k F P t‖ + ‖D.conjugate_dual_list_criterion T k P F t‖ + ‖D.conjugate_dual_list_criterion T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.weighted_norm_mul_le k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(lattice_weight_sum T P t) * √(lattice_weight_sum T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(lattice_weight_sum T P t) * √(lattice_weight_sum T P t))) :=
        mul_le_mul_of_nonneg_left (twisted_real_part_cosine_bound.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [h_loc_18133]; ring

theorem integral_pairing_error_le (D : FiniteComplexExpansion sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_loc_12230 : D.expansion_error_measure T δ F ≠ ⊤) (h_loc_8148 : D.expansion_error_measure T δ P ≠ ⊤) :
    ∫ t, |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t)) ≤
      √(∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) * √(∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) := by
  have h_loc_20774 : ∀ t, 0 ≤ |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t :=
    fun t => mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _)
  have prime_measure_cutoff : ∀ t, 0 ≤ |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t :=
    fun t => mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _)
  have hfg : ∀ t, |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t)) =
      √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) * √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))
        = (√|D.weighted_norm_mul_le k δ t| * √|D.weighted_norm_mul_le k δ t|) * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_norm_mul_lattice_sum D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrable_weight_mul_lattice_sum D hF h_loc_12230 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (h_loc_20774 t)).symm)
  have ad_commutes_with_local_operators : MemLp (fun t => √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_norm_mul_lattice_sum D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrable_weight_mul_lattice_sum D hP h_loc_8148 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (prime_measure_cutoff t)).symm)
  have e1 : ∫ t, √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) ^ (2 : ℝ) =
      ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (h_loc_20774 t)])
  have e2 : ∫ t, √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) ^ (2 : ℝ) =
      ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (prime_measure_cutoff t)])
  calc ∫ t, |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))
      = ∫ t, √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) * √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF ad_commutes_with_local_operators
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end OrbitNormSum

open OrbitNormSum in
theorem FiniteComplexExpansion.error_measure_add_le (D : FiniteComplexExpansion sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.expansion_error_measure T δ (P + Q) ≤ 2 * D.expansion_error_measure T δ P + 2 * D.expansion_error_measure T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurable_norm_mul_lattice_sum D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurable_norm_mul_lattice_sum D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurable_norm_mul_lattice_sum D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t := mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _)
    have hz : 0 ≤ |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T Q t := mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (lattice_weight_sum_add_le hP hQ t) (abs_nonneg (D.weighted_norm_mul_le k δ t))
    calc ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) +
            2 * (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.expansion_error_measure T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.weighted_norm_mul_le k δ t| * lattice_weight_sum T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open OrbitNormSum in
theorem FiniteComplexExpansion.expansion_error_add_bound (D : FiniteComplexExpansion sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (h_loc_12230 : D.expansion_error_measure T δ F ≠ ⊤) (h_loc_8148 : D.expansion_error_measure T δ P ≠ ⊤) :
    |D.expansion_error T δ (F + P) - D.expansion_error T δ F| ≤
      D.complex_expansion_weight * (2 * √((D.expansion_error_measure T δ F).toReal * (D.expansion_error_measure T δ P).toReal) +
        (D.expansion_error_measure T δ P).toReal) := by
  have h_loc_4848 : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have h_ne_47 : D.expansion_error_measure T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_loc_12230,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top h_loc_8148⟩) (D.error_measure_add_le hF hP)
  have diff : D.expansion_error T δ (F + P) - D.expansion_error T δ F =
      ∑ k, ∫ t, (D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k (F + P) (F + P) t).re -
        D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k F F t).re) := by
    unfold FiniteComplexExpansion.expansion_error
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrable_weight_mul_pairing D k h_loc_4848 h_ne_47) (integrable_weight_mul_pairing D k hF h_loc_12230)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (lattice_weight_sum_nonneg_1 _ _ _)
  have le_growth_function : ∀ k, ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t ≤ (D.expansion_error_measure T δ F).toReal := by
    intro k
    rw [error_measure_to_real D hF h_loc_12230]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have h_loc_18346 : ∀ k, ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t ≤ (D.expansion_error_measure T δ P).toReal := by
    intro k
    rw [error_measure_to_real D hP h_loc_8148]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, FiniteComplexExpansion.complex_expansion_weight, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrable_dual_pairing_error D k hF hP h_loc_12230 h_loc_8148
  have hw := integrable_weight_mul_lattice_sum D hP h_loc_8148 k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))) +
        |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k (F + P) (F + P) t).re -
        D.weighted_norm_mul_le k δ t * (D.conjugate_dual_list_criterion T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))) +
            |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => weighted_pairing_diff_bound D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.weighted_norm_mul_le k δ t| * (√(lattice_weight_sum T F t) * √(lattice_weight_sum T P t))) +
            ∫ t, |D.weighted_norm_mul_le k δ t| * lattice_weight_sum T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.expansion_error_measure T δ F).toReal * √(D.expansion_error_measure T δ P).toReal) +
            (D.expansion_error_measure T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (h_loc_18346 k)) hA
        exact (integral_pairing_error_le D k hF hP h_loc_12230 h_loc_8148).trans (mul_le_mul (Real.sqrt_le_sqrt (le_growth_function k))
          (Real.sqrt_le_sqrt (h_loc_18346 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ExtendedRiemannHypothesis_1
