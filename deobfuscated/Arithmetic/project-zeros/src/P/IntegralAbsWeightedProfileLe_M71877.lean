module

public import P.TargetNonnegAndLe_M01200
public import P.LogAbsSubNegLe_M70207

@[expose] public section

namespace ExtendedRiemannHypothesis_1.IntegrableSums.IntegrableSum

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem integral_abs_weighted_profile_le {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ : ℝ} {R : ℕ}
    (hu0 : 1 ≤ u0) (h_ne_zero_829 : 0 < Δ) (h_loc_7337 : Δ ≤ 1) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (τ : G) :
    ∫ u in (0 : ℝ)..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤
      8 * (1 + |γ|) * Δ * (1 + integral_cutoff u0 T) := by
  have h_loc_19033 : 0 < u0 := by linarith
  have adj_101 : 0 ≤ T := le_trans (by positivity) hRT
  have noe_100 : ∀ u, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| ≤ 4 := by
    intro u
    obtain ⟨hS0, hS2⟩ := FieldExtensionMeasures.weighted_group_profile_bounds hψ h_loc_19033 T h_ne_zero_829 R τ u
    obtain ⟨eq_zero_of_rat_mul_integral, -, hf2⟩ := FieldExtensionMeasures.target_nonneg_and_le hψ h_loc_19033 T τ u
    rw [abs_le]
    constructor <;> linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun
      (continuous_abs.measurable.comp ((FieldExtensionMeasures.weighted_group_profile_measurable γ ψ u0 T Δ R τ).sub
        (FieldExtensionMeasures.measurable_target γ ψ u0 T τ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (noe_100 u).trans (le_abs_self _)
  have hsplit : (∫ u in (0 : ℝ)..(R : ℝ) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) +
      (∫ u in (R : ℝ) * Δ..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have h_loc_13265 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) =
      ∫ u in (0 : ℝ)..(R : ℝ) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u| := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun u => |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R)
      (fun k _ => hint _ _)
    simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using h
  have hcell : ∀ r ∈ Finset.range R,
      (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
        (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
    intro r hr
    have hr' : r < R := Finset.mem_range.mp hr
    have hle : (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := by nlinarith
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr'
    have h_mem_771 : ((r : ℝ) + 1) * Δ ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right hrR h_ne_zero_829.le) hRT
    calc (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (2 + |γ|) * Δ * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hle (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          rw [FieldExtensionMeasures.group_profile_eq_interval_integral γ ψ u0 T h_ne_zero_829 hr' τ hu.1.le hu.2]
          exact FieldExtensionMeasures.cell_integral_error_bound hψ hu0 h_ne_zero_829 h_mem_771 τ hu.1.le hu.2.le
      _ = (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hM : 0 ≤ integral_cutoff u0 T := by
    simp only [integral_cutoff]
    exact mul_nonneg h_loc_19033.le (Real.log_nonneg (by
      have := div_nonneg adj_101 h_loc_19033.le
      linarith))
  have hsum : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤
      (2 + |γ|) * Δ * (Δ + integral_cutoff u0 T) := by
    calc ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
        ≤ ∑ r ∈ Finset.range R, (2 + |γ|) * Δ * (Δ * (u0 / (u0 + r * Δ))) :=
          Finset.sum_le_sum hcell
      _ = (2 + |γ|) * Δ * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 + |γ|) * Δ * (Δ + integral_cutoff u0 T) := by
          have hc : 0 ≤ (2 + |γ|) * Δ := mul_nonneg (by positivity) h_ne_zero_829.le
          exact mul_le_mul_of_nonneg_left (prime_matrix_vanishing h_loc_19033 h_ne_zero_829 adj_101 (by linarith)) hc
  have htail : (∫ u in (R : ℝ) * Δ..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ 2 * (2 * Δ) := by
    calc (∫ u in (R : ℝ) * Δ..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|) ≤ ∫ u in (R : ℝ) * Δ..T, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hRT (hint _ _)
            intervalIntegrable_const (fun u hu => ?_)
          have hz : weighted_group_profile_1 γ ψ u0 T Δ R τ u = 0 :=
            FieldExtensionMeasures.weighted_profile_eq_zero γ ψ u0 T Δ R τ (fun r hr h => by
              have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
              have := mul_le_mul_of_nonneg_right hrR h_ne_zero_829.le
              linarith [hu.1, h.2])
          obtain ⟨eq_zero_of_rat_mul_integral, -, hf2⟩ := FieldExtensionMeasures.target_nonneg_and_le hψ h_loc_19033 T τ u
          rw [hz, zero_sub, abs_neg, abs_of_nonneg eq_zero_of_rat_mul_integral]
          exact hf2
      _ = (T - R * Δ) * 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (2 * Δ) := by nlinarith
  rw [← hsplit, ← h_loc_13265]
  have hg := abs_nonneg γ
  have e1 : (2 + |γ|) * (Δ + integral_cutoff u0 T) ≤ 2 * (1 + |γ|) * (1 + integral_cutoff u0 T) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + |γ|) (by linarith : 0 ≤ 1 - Δ),
      mul_nonneg hg (by linarith : 0 ≤ 1 + integral_cutoff u0 T)]
  have e2 : (4 : ℝ) ≤ 4 * (1 + |γ|) * (1 + integral_cutoff u0 T) := by
    nlinarith [mul_nonneg hg hM]
  calc (∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)) +
        (∫ u in (R : ℝ) * Δ..T, |weighted_group_profile_1 γ ψ u0 T Δ R τ u - target γ ψ u0 T τ u|)
      ≤ (2 + |γ|) * Δ * (Δ + integral_cutoff u0 T) + 2 * (2 * Δ) := add_le_add hsum htail
    _ = Δ * ((2 + |γ|) * (Δ + integral_cutoff u0 T) + 4) := by ring
    _ ≤ Δ * (2 * (1 + |γ|) * (1 + integral_cutoff u0 T) + 4 * (1 + |γ|) * (1 + integral_cutoff u0 T)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) h_ne_zero_829.le
    _ ≤ 8 * (1 + |γ|) * Δ * (1 + integral_cutoff u0 T) := by
        nlinarith [mul_nonneg h_ne_zero_829.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + |γ|)
          (by linarith : 0 ≤ 1 + integral_cutoff u0 T))]

end ExtendedRiemannHypothesis_1.IntegrableSums.IntegrableSum
