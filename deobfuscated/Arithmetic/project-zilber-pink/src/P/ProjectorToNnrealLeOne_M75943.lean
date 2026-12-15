module
public import P.UniformEncodingSizeBounds_M52649
public import P.ExistsGaloisExponent_M77931
public import P.PolynomialScaleComparison_M38055
public import P.DyadicIntegralSumBound_M75330
public import P.WittFiltrationFinsetProd_M87557
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.LinearFunctionalBoundOfThresholds_M01794
public import P.ProfileBoundOfMeasurableBounded_M69371

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ArithmeticAverages
open com_125.ValuativeRankOneBounds

section local_section_analytic_derivative_condition
variable {w : FlatUltrafilterModel} {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA is_term_binary_apply : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem profile_sequence_bounded {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    (h_loc_14981 : ∀ μ, γ μ ≤ 1) : nonnegative_function_family_bound n (profile_sequence γ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => ?_⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold profile_sequence
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold profile_sequence
    split_ifs
    · exact h_loc_14981 μ
    · exact zero_le_one
  · simp [profile_sequence]
  · unfold profile_sequence
    split_ifs with h0
    · omega
    · rfl

theorem log_prime_estimate {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ι : Type} [Fintype ι]
    {f : ι → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i μ, f i μ ≤ 1) (hS : 1 ≤ S)
    (hc : (Fintype.card ι : ℝ) ≤ S) (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    prime_family_estimate ω S n (fun (_ : Nat.Primes) i => profile_sequence (f i)) := by
  refine ⟨fun P _ => ⟨fun i => profile_sequence_bounded hn (hf i) (hf1 i), fun i d μ => ?_⟩, hc, hP⟩
  have : profile_sequence (f i) d μ ≤ 1 := by
    unfold profile_sequence
    split_ifs
    · exact hf1 i μ
    · exact zero_le_one
  exact le_trans (by exact_mod_cast this) hS

theorem measurable_ball_weight_projection (g : FiniteSetWithZeroAndFinset) (L m A α : ℕ) (ℓ wd : ℝ) :
    Measurable fun ν => (conjugate_projector_intertwining A α (ball_weight_function g L m ℓ wd ν)).toNNReal := by
  have hc : Continuous (conjugate_projector_intertwining A α) := by
    unfold conjugate_projector_intertwining
    fun_prop
  exact (hc.measurable.comp (measurable_ball_weight g L m ℓ wd)).real_toNNReal

theorem projector_to_nnreal_le_one (A α : ℕ) (x : ℝ) : (conjugate_projector_intertwining A α x).toNNReal ≤ 1 := by
  have : conjugate_projector_intertwining A α x ≤ 1 := min_le_left _ _
  exact Real.toNNReal_le_one.mpr this

theorem profile_sequence_coe_le_one {γ : ℝ → ℝ≥0} (h_loc_14981 : ∀ μ, γ μ ≤ 1) (d : ℕ) (μ : ℝ) :
    (profile_sequence γ d μ : ℝ) ≤ 1 := by
  have : profile_sequence γ d μ ≤ 1 := by
    unfold profile_sequence
    split_ifs
    · exact h_loc_14981 μ
    · exact zero_le_one
  exact_mod_cast this

theorem ball_index_exp_bounds {g : FiniteSetWithZeroAndFinset} {L m : ℕ} {wd : ℝ} (par_101 : 2 ≤ (m : ℝ)) (hj : 0 < g.ball_scale_bound L)
    (h_loc_12511 : g.ball_scale_bound L ≤ (m : ℝ) * wd) :
    0 ≤ ball_index g L m ((m : ℝ) * wd) ∧
    g.ball_scale_bound L / 2 * Real.exp (((ball_index g L m ((m : ℝ) * wd) : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
      ((m : ℝ) ^ 40)⁻¹) ≤ 3 * ((m : ℝ) * wd) := by
  have hm : 1 ≤ (m : ℝ) := by linarith
  have h_lt_445 : 0 < ((m : ℝ) ^ 40)⁻¹ := by positivity
  have h_le_8371 : ((m : ℝ) ^ 40)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) (par_101.trans (le_self_pow₀ hm (by norm_num)))
  have hj2 : 0 < g.ball_scale_bound L / 2 := by positivity
  have hx1 : 1 ≤ (m : ℝ) * wd / (g.ball_scale_bound L / 2) := by
    rw [le_div_iff₀ hj2]
    linarith
  have exh_100 : 0 ≤ Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) := Real.log_nonneg hx1
  have h_le_937 : ball_index g L m ((m : ℝ) * wd) =
      ⌊Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := rfl
  refine ⟨?_, ?_⟩
  · rw [h_le_937]
    exact Int.floor_nonneg.mpr (div_nonneg exh_100 h_lt_445.le)
  · have hfl : ((ball_index g L m ((m : ℝ) * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
        Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) := by
      rw [h_le_937]
      have := Int.floor_le (Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) / ((m : ℝ) ^ 40)⁻¹)
      rwa [le_div_iff₀ h_lt_445] at this
    have h_loc_19016 : (log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
      unfold log_scale_index
      have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ by positivity)
      have h2 : ((⌈(1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹⌉₊ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          ((1 / 20 : ℝ) / ((m : ℝ) ^ 40)⁻¹ + 1) * ((m : ℝ) ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hc.le h_lt_445.le
      rw [add_mul, div_mul_cancel₀ _ h_lt_445.ne'] at h2
      linarith
    have hsum : (((ball_index g L m ((m : ℝ) * wd) : ℤ) : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) *
        ((m : ℝ) ^ 40)⁻¹ ≤ Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) + 1 := by
      rw [add_mul]
      linarith
    have hM : 0 ≤ (m : ℝ) * wd := by linarith
    calc g.ball_scale_bound L / 2 * Real.exp ((((ball_index g L m ((m : ℝ) * wd) : ℤ) : ℝ) +
          log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.ball_scale_bound L / 2 * Real.exp (Real.log ((m : ℝ) * wd / (g.ball_scale_bound L / 2)) + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) * wd * Real.exp 1 := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
          field_simp
      _ ≤ 3 * ((m : ℝ) * wd) := by
          have := Real.exp_one_lt_d9
          nlinarith

theorem integral_ball_weight_le {g : FiniteSetWithZeroAndFinset} {L m h : ℕ} {ℓ wd : ℝ} {iA is_term_binary_apply : ℕ → ℕ} (hm : 2 ≤ m)
    (hℓ : 1 ≤ ℓ) (h_loc_18223 : 0 < wd) (hj : 0 < g.ball_scale_bound L) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply) :
    ∫ μ, ball_weight_function g L m ℓ wd μ ≤ 2 * ((m : ℝ) * wd) := by
  have hle : ∀ μ, ball_weight_function g L m ℓ wd μ ≤ (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ := by
    intro μ
    by_cases h1 : μ ≤ g.ball_scale_bound L / 3
    · rw [hE.2.2.2.2 μ h1]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    by_cases h2 : 2 * ((m : ℝ) * wd) < μ
    · rw [ball_weight_eq_zero_of_gt hm hℓ h_loc_18223 h2]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
    have h_loc_21736 : g.ball_scale_bound L / 3 < μ := lt_of_not_ge h1
    have h2' : μ ≤ 2 * ((m : ℝ) * wd) := le_of_not_gt h2
    rw [Set.indicator_of_mem (show μ ∈ Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd)) from ⟨by linarith, h2'⟩)]
    exact (ball_weight_mem_unit_interval hm hℓ μ).2
  have hint : Integrable ((Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  calc ∫ μ, ball_weight_function g L m ℓ wd μ ≤ ∫ μ, (Set.Icc (0 : ℝ) (2 * ((m : ℝ) * wd))).indicator 1 μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (ball_weight_mem_unit_interval hm hℓ μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = 2 * ((m : ℝ) * wd) := by
        rw [integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]

theorem local_ball_estimate_large_exponent (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) (hE : finite_ball_bound_condition g L m h ℓ wd iA is_term_binary_apply)
    (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (h_arg_7262 : 10 ≤ κ₃) (h_arg_13598 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, MeasureParameterBounds κ₃ ω g L m h k Y ℓ S G wd → polynomial_scale_bound κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.ball_scale_bound L / 2 * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun μ =>
          (conjugate_projector_intertwining (2 ^ h) α (log_interval_term ((fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.ball_scale_bound L / 2) j₁ j₂ μ)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, log_interval_term ((fun x => (scaled_error (200 * ℓ) (nonnegative_cutoff (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.ball_scale_bound L / 2) j₁ j₂ μ) +
          g.ball_scale_bound L / 2 * Real.exp (((j₂ : ℝ) + log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => profile_sequence fun ν =>
              (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - ((h_loc_2624 x).1 : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hreg := h_le_8075.ultrafilter_scale_of_bounds
  have h_loc_11887 := h_le_8075.kappa_bound
  have h_loc_20933 : (10 : ℝ) ^ 6 ≤ m := h_le_8075.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have h_loc_23909 : (2 : ℝ) ≤ m := le_trans (by norm_num) h_loc_20933
  have par_101 : 2 ≤ m := by exact_mod_cast h_loc_23909
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_le_7570 : (1 : ℝ) ≤ ℓ := by linarith [h_le_8075.log_bound_3]
  have h_loc_8110 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_le_3233 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_loc_8110 (by omega)) h_le_8075.log_sum_identity
  have h_loc_22687 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_le_8075.bound_refl
  have h_le_8782 : S ^ 10 ≤ wd := scale_pow_le_width h_le_8075
  have h_loc_20383 : 0 < wd := lt_of_lt_of_le (by positivity) h_le_8782
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := h_le_8075.generated_subring_le
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_loc_18478 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have h_le_4147 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have h_loc_7619 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have h_loc_23236 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have h_mem_1963 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := h_le_8075.log_prime_pow_le_sq P hP
    have hlo_200 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have h_le_1816 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans h_le_1816) hlo_200 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_loc_22687
  have hj : 0 < g.ball_scale_bound L := by
    unfold FiniteSetWithZeroAndFinset.ball_scale_bound FiniteSetWithZeroAndFinset.finite_ball_bound
    exact mul_pos g.beta_condition (Real.exp_pos _)
  have h_loc_12511 : g.ball_scale_bound L ≤ (m : ℝ) * wd := by
    calc g.ball_scale_bound L ≤ g.ball_scale_bound L * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := h_le_8075.half_le_step
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_loc_20383.le hm1
  obtain ⟨hj₂, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := ball_index_exp_bounds h_loc_23909 hj h_loc_12511
  have h_lt_686 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have h_loc_3593 := parabolic_lie_automorphism_exp_of_nilpotent_ad.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (ball_index g L m ((m : ℝ) * wd)) (h_le_8075.mono h_arg_7262 h_arg_13598)
    (polynomial_scale_bound_mono h_le_8075 h_arg_13598 (polynomial_scale_bound_one h_le_8075 hq)) le_rfl hj₂ h_loc_3593
  have hint := integral_ball_weight_le par_101 h_le_7570 h_loc_20383 hj hE
  have h_integrable_74 : 0 ≤ ∫ μ, ball_weight_function g L m ℓ wd μ :=
    integral_nonneg fun μ => (ball_weight_mem_unit_interval par_101 h_le_7570 μ).1
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_lt_1202 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have ten_101 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_loc_8110 h_arg_13598
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ h_loc_8110 (by omega)
  have first_period_eq : 0 ≤ (m : ℝ) * wd := by positivity
  have h_loc_1940 : 0 ≤ g.ball_scale_bound L / 2 * Real.exp (((ball_index g L m ((m : ℝ) * wd) : ℝ) +
      log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have h_loc_3471 : Real.log q * (∫ μ, ball_weight_function g L m ℓ wd μ) +
      g.ball_scale_bound L / 2 * Real.exp (((ball_index g L m ((m : ℝ) * wd) : ℝ) +
        log_scale_index (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, ball_weight_function g L m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint h_integrable_74 (by positivity)
    have h2 := mul_le_mul parabolic_lie_automorphism_exp_of_nilpotent_ad ten_101 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have finite_module_eq := mul_le_mul_of_nonneg_left h_loc_3471 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have h_loc_1187 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) h_loc_22687)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) h_le_8782)
  have h_loc_16581 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) h_loc_1187
  have h_loc_542 : (200 * ℓ) ^ κ ≤ m := h_le_8075.log_sum_identity
  have h_loc_22868 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := h_loc_1187.trans (le_self_pow₀ h_loc_16581 (by norm_num))
    have h_loc_9582 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul h_loc_18478 (mul_le_mul_of_nonneg_left h_loc_542 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := h_le_8075.fourth_pow_le_power
  have h_loc_6258 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) h_loc_22868
  have hmeas : ∀ α : ℕ, Measurable fun ν => (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd ν)).toNNReal :=
    fun α => measurable_ball_weight_projection g L m (2 ^ h) α ℓ wd
  have h_le_3549 : ∀ (α : ℕ) μ, (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => projector_to_nnreal_le_one _ _ _
  have H2 : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    FlatUltrafilterModel.BaseChangeCompatibility.mono' H1 finite_module_eq le_rfl
  have h_loc_12910 : prime_family_estimate ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd ν)).toNNReal) :=
    log_prime_estimate le_rfl (fun α => hmeas α) (fun α => h_le_3549 α) hS1 h_loc_7619 (h_mem_1963 1 (by omega))
  have binary_cubic_covariant : w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => FlatUltrafilterModel.prime_weight_estimate_1.scale_data_of_finite_set (by omega) h_loc_12910 (H2 X hX)
  have h_loc_5527 : prime_family_estimate ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) α (ball_weight_function g L m ℓ wd ν)).toNNReal) :=
    log_prime_estimate (by omega) (fun α => hmeas α) (fun α => h_le_3549 α) hS1 h_loc_7619 (h_mem_1963 (2 * m) le_rfl)
  have valuation_absolute_value_bound_2 : w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine PrimeMeasure_5.reindex_prime_family Fin.revPerm (fun _ => rfl) h_loc_5527 (fun P _ α => ?_) binary_cubic_covariant
    have hα := α.isLt
    have h_loc_12697 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [h_loc_12697]
  have polynomial_descent_property := FlatUltrafilterModel.BaseChangeCompatibility.witt_filtration_finset_prod (w := w) hreg (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => h_loc_6258)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h_loc_22868)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => profile_sequence_bounded (by omega) (hmeas _) (h_le_3549 _))
    (fun _ P α d μ => profile_sequence_coe_le_one (h_le_3549 _) d μ)
    (uniform_encoding_size_bounds h_le_8075 hq (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => valuation_absolute_value_bound_2)
  have h_loc_21082 : prime_family_estimate ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal) :=
    log_prime_estimate (by omega) (fun y => hmeas _) (fun y => h_le_3549 _) hS1 h_loc_23236 (h_mem_1963 (2 * m) le_rfl)
  have binary_polynomial_absolute_value_condition := PrimeMeasure_5.reindex_prime_family h_loc_2624.symm (q := fun _ => q) (fun _ => rfl) h_loc_21082
    (a' := fun (_ : Nat.Primes) (x : σ) => profile_sequence fun ν =>
      (conjugate_projector_intertwining (2 ^ h) (2 ^ h - 1 - ((h_loc_2624 x).1 : ℕ)) (ball_weight_function g L m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) polynomial_descent_property
  refine FlatUltrafilterModel.BaseChangeCompatibility.mono' binary_polynomial_absolute_value_condition (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end local_section_analytic_derivative_condition

end ArithmeticAverages
end com_125
