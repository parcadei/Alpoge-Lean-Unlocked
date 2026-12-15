module

public import P.WeightedGroupProfile_M39422
public import P.DistanceExtrapolationNonneg_M48968
public import P.SupportedWeightIntervalBound_M05336
public import P.ContDiffClmApplyOfContDiff_M30272
public import P.IntegralLowerOfInteriorBound_M57483
public import P.SumExpAdmissibleScalesLe_M11420
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums

open MeasureTheory

theorem profile_kernel_measurable_and_bounded {η β a Δ : ℝ} (hη : 0 < η) (h_le_2958 : η ≤ β) (h_arg_4317 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k)
    (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (profile_kernel η β a Δ ψ) ∧
      (∀ u, 0 ≤ profile_kernel η β a Δ ψ u ∧ profile_kernel η β a Δ ψ u ≤ weighted_sequence_bound_1 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → profile_kernel η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * weighted_sequence_bound_1 η β ψ ≤ profile_kernel η β a Δ ψ u) ∧
      eVariationOn (profile_kernel η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * weighted_sequence_bound_1 η β ψ) ∧
      weighted_sequence_bound_1 η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, profile_kernel η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |profile_kernel η β a Δ ψ u - (∫ v in a..a + Δ, profile_kernel η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, profile_kernel η β a Δ ψ v ∧
      ∑ s ∈ admissible_scales η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := WeightedSum.profile_kernel_measurable_and_bounds hη h_le_2958 h_arg_4317 hΔ ha h_ne_zero_999 h_loc_23639
  have hei_109 : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * weighted_sequence_bound_1 η β ψ ≤ profile_kernel η β a Δ ψ u := fun u h1 h2 =>
    WeightedSum.supported_weight_interval_bound hη h_le_2958 h_arg_4317 hΔ ha h_ne_zero_999 h_loc_23639 u h1 h2
  obtain ⟨m1, dot_product_singleton_words⟩ := WeightedSum.integral_lower_of_interior_bound hη h_le_2958 h_arg_4317 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) hei_109
  exact ⟨hm, hb, hsupp, hei_109, WeightedSum.profile_kernel_variation_le hη h_le_2958 h_arg_4317 hΔ ha h_ne_zero_999 h_loc_23639, m1, dot_product_singleton_words,
    WeightedSum.sum_exp_admissible_scales_le hη h_le_2958 h_arg_4317 ha⟩

theorem interval_integral_le_integral_majorant {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem extrapolation_le_sum_indicators {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (h_ne_zero_999 : ∀ k, 0 ≤ ψ k)
    (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    distance_sq_extrapolation_bound η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_999 k) _
  unfold distance_sq_extrapolation_bound
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases h_loc_6142 : ψ j = 0
    · rw [h_loc_6142]; exact hG
    have h_loc_22640 : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => h_loc_6142 (h_loc_23639 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have h_le_4657 : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_999 k) _) h_le_4657
  · exact hG

theorem extrapolation_support_bound {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (h_ne_zero_999 : ∀ k, 0 ≤ ψ k) (h_loc_23639 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ admissible_scales η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, distance_sq_extrapolation_bound η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ distance_sq_extrapolation_bound η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η ψ s u ≤ η * weighted_sequence_bound_1 η β ψ ∧
      ∫ u in (0 : ℝ)..T, distance_sq_extrapolation_bound η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * weighted_sequence_bound_1 η β ψ) := by
  have hsupp : ∀ u, distance_sq_extrapolation_bound η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold distance_sq_extrapolation_bound at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have h_loc_22640 : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (h_loc_23639 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ distance_sq_extrapolation_bound η ψ s u := fun u => by
    unfold distance_sq_extrapolation_bound
    split_ifs
    · exact h_ne_zero_999 _
    · exact le_rfl
  have commute_adjoin_of_commute_pow : Measurable (distance_sq_extrapolation_bound η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have h_loc_16545 : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have h_ne_zero_631 : Integrable G := integrable_finsetSum _ fun k _ => h_loc_16545 k
  have h_mem_879 : ∫ u, G u = η * weighted_sequence_bound_1 η β ψ := by
    rw [integral_finsetSum _ fun k _ => h_loc_16545 k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold weighted_sequence_bound_1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := extrapolation_le_sum_indicators hη h_ne_zero_999 h_loc_23639 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← h_mem_879]
    exact interval_integral_le_integral_majorant commute_adjoin_of_commute_pow.aestronglyMeasurable h_ne_zero_631 hnn hle T
  · rw [← h_mem_879, ← integral_const_mul]
    refine interval_integral_le_integral_majorant (f := fun u => distance_sq_extrapolation_bound η ψ s u * Real.exp (-u))
      (commute_adjoin_of_commute_pow.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (h_ne_zero_631.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show distance_sq_extrapolation_bound η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : distance_sq_extrapolation_bound η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => h_ne_zero_999 k) _)
    calc distance_sq_extrapolation_bound η ψ s u * Real.exp (-u) ≤ distance_sq_extrapolation_bound η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * distance_sq_extrapolation_bound η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end ExtendedRiemannHypothesis_1.IntegrableSums
