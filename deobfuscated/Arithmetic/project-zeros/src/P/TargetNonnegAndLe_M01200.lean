module

public import P.WeightedGroupProfile_M39422
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.FieldExtensionMeasures

open MeasureTheory Complex

variable {G : Type*} [Group G] [Fintype G]

theorem target_eq_on_interval (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) {u : ℝ} (hu : 0 ≤ u)
    (h_loc_1774 : u ≤ T) :
    target γ ψ u0 T τ u = u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) := by
  unfold target
  rw [if_pos ⟨hu, h_loc_1774⟩]

theorem measurable_target (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) (τ : G) :
    Measurable (target γ ψ u0 T τ) := by
  unfold target
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem target_nonneg_and_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0) (T : ℝ)
    (τ : G) (u : ℝ) :
    0 ≤ target γ ψ u0 T τ u ∧ target γ ψ u0 T τ u ≤ 2 * (u0 / (u0 + max u 0)) ∧
      target γ ψ u0 T τ u ≤ 2 := by
  have twisted_real_part_cosine_bound : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  unfold target
  split_ifs with h
  · obtain ⟨h0, hT⟩ := h
    have hb : 0 < u0 / (u0 + u) := div_pos hu0 (by linarith)
    have hb1 : u0 / (u0 + u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr := abs_le.mp (twisted_real_part_cosine_bound u)
    rw [max_eq_left h0]
    refine ⟨mul_nonneg hb.le (by linarith), by nlinarith, by nlinarith⟩
  · have h1 : 0 < u0 + max u 0 := by have := le_max_right u 0; linarith
    exact ⟨le_rfl, by positivity, by norm_num⟩

theorem target_interval_integrable {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ}
    (hu0 : 0 < u0) (T : ℝ) (τ : G) (a b : ℝ) :
    IntervalIntegrable (target γ ψ u0 T τ) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (measurable_target γ ψ u0 T τ).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨h0, -, h2⟩ := target_nonneg_and_le hψ hu0 T τ u
  show ‖target γ ψ u0 T τ u‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h2

theorem target_lipschitz_on_interval {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T a u v : ℝ}
    (hu0 : 1 ≤ u0) (ha : 0 ≤ a) (hau : a ≤ u) (h_loc_1774 : u ≤ T) (hav : a ≤ v) (h_loc_17048 : v ≤ T)
    (τ : G) :
    |target γ ψ u0 T τ u - target γ ψ u0 T τ v| ≤ (2 + |γ|) * (u0 / (u0 + a)) * |u - v| := by
  have twisted_real_part_cosine_bound : ∀ x : ℝ, |(ψ τ * cexp (γ * x * I)).re| ≤ 1 := fun x =>
    (abs_re_le_norm _).trans (by
      rw [norm_mul, show (γ : ℂ) * x * I = ((γ * x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
      exact hψ τ)
  have h_loc_19033 : 0 < u0 := by linarith
  have hu : 0 ≤ u := ha.trans hau
  have wed_100 : 0 ≤ v := ha.trans hav
  rw [target_eq_on_interval γ ψ u0 T τ hu h_loc_1774, target_eq_on_interval γ ψ u0 T τ wed_100 h_loc_17048]
  set bu := u0 / (u0 + u) with hbu
  set bv := u0 / (u0 + v) with hbv
  set bounded_aeval_int := u0 / (u0 + a) with hba
  set is_unit_det_of_mem_group := (ψ τ * cexp (γ * u * I)).re with hgu
  set exists_uniform_exponent_for_matrix_coefficients := (ψ τ * cexp (γ * v * I)).re with h_loc_6259
  have h_loc_14842 := abs_le.mp (twisted_real_part_cosine_bound u)
  have h_ne_zero_932 : 0 ≤ bounded_aeval_int := div_nonneg h_loc_19033.le (by linarith)
  have h_le_5818 : 0 ≤ bv := div_nonneg h_loc_19033.le (by linarith)
  have h_le_7051 : |bu - bv| ≤ bounded_aeval_int * |u - v| := by
    have hp : 0 < (u0 + u) * (u0 + v) := mul_pos (by linarith) (by linarith)
    have e : bu - bv = u0 * (v - u) / ((u0 + u) * (u0 + v)) := by
      rw [hbu, hbv]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos h_loc_19033, abs_of_pos hp, abs_sub_comm v u,
      div_le_iff₀ hp]
    have key : u0 ≤ bounded_aeval_int * ((u0 + u) * (u0 + v)) := by
      rw [hba, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have h1 : u0 + a ≤ u0 + u := by linarith
      have h2 : 1 ≤ u0 + v := by linarith
      have h3 : (u0 + a) * 1 ≤ (u0 + u) * (u0 + v) :=
        mul_le_mul h1 h2 zero_le_one (by linarith)
      nlinarith
    have hab := abs_nonneg (u - v)
    nlinarith
  have hguv : |is_unit_det_of_mem_group - exists_uniform_exponent_for_matrix_coefficients| ≤ |γ| * |u - v| := by
    have e : is_unit_det_of_mem_group - exists_uniform_exponent_for_matrix_coefficients = (ψ τ * (cexp (γ * u * I) - cexp (γ * v * I))).re := by
      rw [hgu, h_loc_6259, mul_sub, Complex.sub_re]
    rw [e]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ |γ| * |u - v| := by
      have e2 : cexp (γ * u * I) - cexp (γ * v * I) =
          cexp (γ * v * I) * (cexp (I * ((γ * (u - v) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        push_cast
        ring
      rw [e2, norm_mul, show (γ : ℂ) * v * I = ((γ * v : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul]
    calc ‖ψ τ‖ * ‖cexp (γ * u * I) - cexp (γ * v * I)‖ ≤ 1 * (|γ| * |u - v|) :=
          mul_le_mul (hψ τ) parabolic_lie_automorphism_exp_of_nilpotent_ad (norm_nonneg _) zero_le_one
      _ = |γ| * |u - v| := one_mul _
  have h_le_987 : bv ≤ bounded_aeval_int := div_le_div_of_nonneg_left h_loc_19033.le (by linarith) (by linarith)
  have h1 : |1 + is_unit_det_of_mem_group| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : bu * (1 + is_unit_det_of_mem_group) - bv * (1 + exists_uniform_exponent_for_matrix_coefficients) = (bu - bv) * (1 + is_unit_det_of_mem_group) + bv * (is_unit_det_of_mem_group - exists_uniform_exponent_for_matrix_coefficients) := by ring
  rw [e]
  calc |(bu - bv) * (1 + is_unit_det_of_mem_group) + bv * (is_unit_det_of_mem_group - exists_uniform_exponent_for_matrix_coefficients)| ≤ |bu - bv| * |1 + is_unit_det_of_mem_group| + bv * |is_unit_det_of_mem_group - exists_uniform_exponent_for_matrix_coefficients| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h_le_5818]
    _ ≤ (bounded_aeval_int * |u - v|) * 2 + bounded_aeval_int * (|γ| * |u - v|) :=
        add_le_add (mul_le_mul h_le_7051 h1 (abs_nonneg _) (by positivity))
          (mul_le_mul h_le_987 hguv (abs_nonneg _) h_ne_zero_932)
    _ = (2 + |γ|) * bounded_aeval_int * |u - v| := by ring

theorem weighted_group_profile_measurable (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) :
    Measurable (weighted_group_profile_1 γ ψ u0 T Δ R τ) := by
  unfold weighted_group_profile_1
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem group_profile_eq_interval_integral (γ : ℝ) (ψ : G → ℂ) (u0 T : ℝ) {Δ : ℝ} (h_ne_zero_829 : 0 < Δ) {R r : ℕ}
    (hr : r < R) (τ : G) {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    weighted_group_profile_1 γ ψ u0 T Δ R τ u =
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold weighted_group_profile_1
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ eva_108
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply eva_108
    have a1 : (r' : ℝ) < r + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_ne_zero_829.le
      linarith
    have a2 : (r : ℝ) < r' + 1 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc h_ne_zero_829.le
      linarith
    have evr_100 : r' < r + 1 := by exact_mod_cast a1
    have blm_100 : r < r' + 1 := by exact_mod_cast a2
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr) h

theorem weighted_profile_eq_zero (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) {u : ℝ}
    (hu : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ)) :
    weighted_group_profile_1 γ ψ u0 T Δ R τ u = 0 := by
  unfold weighted_group_profile_1
  exact Finset.sum_eq_zero fun r hr => if_neg (hu r (Finset.mem_range.mp hr))

theorem profile_interval_average {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_ne_zero_829 : 0 < Δ) (r : ℕ) (τ : G) :
    0 ≤ (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ∧
      (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ ≤ 2 := by
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have hI := target_interval_integrable (γ := γ) hψ hu0 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have h0 : 0 ≤ ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v :=
    intervalIntegral.integral_nonneg hle fun v _ => (target_nonneg_and_le hψ hu0 T τ v).1
  have h2 : (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) ≤
      ∫ _ in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hle hI intervalIntegrable_const
      fun v _ => (target_nonneg_and_le hψ hu0 T τ v).2.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  refine ⟨div_nonneg h0 h_ne_zero_829.le, (div_le_iff₀ h_ne_zero_829).mpr ?_⟩
  nlinarith

theorem weighted_group_profile_bounds {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 : ℝ} (hu0 : 0 < u0)
    (T : ℝ) {Δ : ℝ} (h_ne_zero_829 : 0 < Δ) (R : ℕ) (τ : G) (u : ℝ) :
    0 ≤ weighted_group_profile_1 γ ψ u0 T Δ R τ u ∧ weighted_group_profile_1 γ ψ u0 T Δ R τ u ≤ 2 := by
  by_cases h : ∃ r < R, (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [group_profile_eq_interval_integral γ ψ u0 T h_ne_zero_829 hr τ h1 h2]
    exact profile_interval_average hψ hu0 T h_ne_zero_829 r τ
  · have h' : ∀ r < R, ¬((r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ) :=
      fun r hr hh => h ⟨r, hr, hh⟩
    rw [weighted_profile_eq_zero γ ψ u0 T Δ R τ h']
    norm_num

theorem cell_integral_error_bound {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} (hu0 : 1 ≤ u0)
    (h_ne_zero_829 : 0 < Δ) {r : ℕ} (h_mem_771 : ((r : ℝ) + 1) * Δ ≤ T) (τ : G) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u ≤ ((r : ℝ) + 1) * Δ) :
    |(∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ - target γ ψ u0 T τ u| ≤
      (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
  have h_loc_19033 : 0 < u0 := by linarith
  have hr0 : 0 ≤ (r : ℝ) * Δ := by positivity
  have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ u0 / (u0 + r * Δ) := div_nonneg h_loc_19033.le (by linarith)
  set C := (2 + |γ|) * (u0 / (u0 + r * Δ)) * Δ with hC
  set compatible_presentation_maps := ∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v with h_loc_17819
  have hI := target_interval_integrable (γ := γ) hψ h_loc_19033 T τ ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ)
  have hbound : ∀ v ∈ Set.uIoc ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ),
      ‖target γ ψ u0 T τ v - target γ ψ u0 T τ u‖ ≤ C := by
    intro v wed_100
    rw [Set.uIoc_of_le hle] at wed_100
    rw [Real.norm_eq_abs]
    refine (target_lipschitz_on_interval hψ hu0 hr0 wed_100.1.le (wed_100.2.trans h_mem_771) hu1 (hu2.trans h_mem_771) τ).trans ?_
    rw [hC]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) analytic_polynomial_condition_of_special_linear)
    rw [abs_le]
    constructor <;> nlinarith [wed_100.1, wed_100.2]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun v => target γ ψ u0 T τ v - target γ ψ u0 T τ u) hbound
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hn
  have h_loc_2170 : ((r : ℝ) + 1) * Δ - r * Δ = Δ := by ring
  rw [h_loc_2170, Real.norm_eq_abs, abs_of_pos h_ne_zero_829] at hn
  have e : compatible_presentation_maps / Δ - target γ ψ u0 T τ u = (compatible_presentation_maps - Δ * target γ ψ u0 T τ u) / Δ := by
    field_simp
  rw [e, abs_div, abs_of_pos h_ne_zero_829, div_le_iff₀ h_ne_zero_829]
  calc |compatible_presentation_maps - Δ * target γ ψ u0 T τ u| ≤ C * Δ := hn
    _ = (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) * Δ := by rw [hC]; ring

end ExtendedRiemannHypothesis_1.IntegrableSums.FieldExtensionMeasures
