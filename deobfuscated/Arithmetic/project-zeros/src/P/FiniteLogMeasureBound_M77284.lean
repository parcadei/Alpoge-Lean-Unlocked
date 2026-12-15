module
public import P.FiniteMeasureScaleBounds_M03453
public import P.RootCertificateAffineRelations_M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

def finite_log_measure_condition : Prop :=
  ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁],
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer → h_arg_10194 ≤ Real.log RationalGradedStabilizer →
    Real.log RationalGradedStabilizer + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ h_loc_22155 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero h_loc_22155, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q₂ ≤ h_loc_22155 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ h_loc_22155 ∧
      (h_loc_22155 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ h_arg_10194 ≤ Real.log h_loc_22155 ∧ Real.log h_loc_22155 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc h_loc_22155 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) ∧
      Nonempty (∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc Q₃ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η))

theorem finite_log_measure_bound : finite_log_measure_condition := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ _ _ _ hN hR h_le_4957 hl₁ hl₂ h_arg_2746
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one pol_110
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_3591 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have h_le_3191 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_4642 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ pol_110 (by norm_num : 2 ≤ 2000)) hR.env.cubic_splitting_bound
  have h_loc_24536 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := le_trans h_loc_24536 h_le_4642
  have log_height_linear_family : 0 < h := lt_of_lt_of_le zero_lt_one h_le_3732
  have h_loc_14488 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  set f : ℝ := 4 ^ coordinates_of_weight_operator β r * ((coordinates_of_weight_operator β r : ℝ) + 1) * sc.T ^ 10 with h_arg_5757
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]))
      h_ne_zero_1243
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_loc_2988 : (1 : ℝ) ≤ RationalGradedStabilizer := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne RationalGradedStabilizer)
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have h_le_565 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.hundred_le_u_of_scale_separation
    have h2 := hR.log_margin_le
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have h_le_2418 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_3732 h_loc_24536) h_loc_3705
  set Q₂ : ℕ := ⌈x₂⌉₊ with h_arg_1911
  have h_le_7614 : x₂ ≤ Q₂ := Nat.le_ceil _
  have h_loc_18043 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_loc_22957 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_loc_5132 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) RationalGradedStabilizer with hy
  have hy1 : 1 ≤ y := le_trans h_loc_2988 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set h_loc_22155 : ℕ := ⌈y⌉₊ with h_arg_8209
  have h_le_4738 : y ≤ h_loc_22155 := Nat.le_ceil _
  have h_loc_4374 : (h_loc_22155 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_loc_23371 : NeZero h_loc_22155 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_loc_20665 : (0 : ℝ) < h_loc_22155 := lt_of_lt_of_le hy0 h_le_4738
  set x₃ : ℝ := (h_loc_22155 : ℝ) * sc.T ^ 10 with hx₃
  have h_le_2975 : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) h_ne_zero_1243
  set Q₃ : ℕ := ⌈x₃⌉₊ with h_arg_1896
  have h_le_5476 : x₃ ≤ Q₃ := Nat.le_ceil _
  have h_loc_22629 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_loc_20022 : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have filter_le_at_top : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * RationalGradedStabilizer := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left h_loc_18043 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * RationalGradedStabilizer := mul_le_mul_of_nonneg_left h_le_4957 (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * RationalGradedStabilizer) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log RationalGradedStabilizer := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have spe_100 := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have h_loc_7344 : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 filter_le_at_top
  have h_le_6671 : Real.log h_loc_22155 ≤ Real.log 2 + B := by
    have := Real.log_le_log h_loc_20665 h_loc_4374
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have h_le_4012 : Real.log Q₃ ≤ Real.log 2 + Real.log h_loc_22155 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) h_loc_22629
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have h_loc_13126 : (RationalGradedStabilizer : ℝ) ≤ h_loc_22155 := le_trans (le_max_right _ _) h_le_4738
  have h_le_7798 : h_arg_10194 ≤ Real.log h_loc_22155 := hl₁.trans (Real.log_le_log (by positivity) h_loc_13126)
  have h_le_5465 : Real.log h_loc_22155 + 10 * Real.log sc.T ≤ US := by linarith
  have h_le_6226 : Real.log Q₃ ≤ US := by linarith
  have h_loc_3760 : (h_loc_22155 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_1243) h_le_5476
  have h_le_8269 : h_arg_10194 ≤ Real.log Q₃ := h_le_7798.trans (Real.log_le_log h_loc_20665 h_loc_3760)
  have h_le_2898 : ∀ x : AdmissibleScale Φ β r, Nonempty (w.InvariantPairApproximation sc h_loc_22155 ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) := fun x =>
    (hR.exists_uniform_prime_thresholds _ (root_certificate_affine_relations hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 h_loc_22155 h_le_7798 (by linarith)
  have h_le_547 : ∀ x : AdmissibleScale Φ β r, Nonempty (w.InvariantPairApproximation sc Q₃ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η)) := fun x =>
    (hR.exists_uniform_prime_thresholds _ (root_certificate_affine_relations hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ h_le_8269 h_le_6226
  refine ⟨Q₂, h_loc_22155, Q₃, h_loc_22957, h_loc_23371, h_loc_20022, h_le_7614, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_4738,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_4738, h_le_5476, h_le_7798, h_le_5465, h_le_6226,
    ⟨fun x => (h_le_2898 x).some⟩, ⟨fun x => (h_le_547 x).some⟩⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures
