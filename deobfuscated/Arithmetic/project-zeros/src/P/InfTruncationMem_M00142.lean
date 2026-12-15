module
public import P.Core_M91773
import P.ValuationMonomialLtComparison_M68443

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.MatrixIntegral
open Closed_1 valuation_descent

theorem antitone_negative_indicator {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integral_le_of_shift_difference_1 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integral_bound_of_antitone_1 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_negative_indicator hm).intervalIntegrable,
      intervalIntegral.integral_div, integral_step_eq_sum_1 (by linarith) hs (antitone_negative_indicator hm)]
    have h := integral_le_of_shift_difference_1 mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : Closed_1} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def subspace_profile (n : T.Sub ι) (t : ℝ) : ℝ := T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.o.pow ι))

private theorem inf_truncation_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (transform_mem_of_mem t (T.mem_valuation_subring_of_is_integral_2 ι))

private theorem monotone_integral_profile (hn : n ∈ T.L ι) : Monotone (subspace_profile n) := fun _ _ h =>
  chart_density_mono_1 (inf_truncation_mem hn _) (inf_truncation_mem hn _) (inf_le_inf_left n (span_power_bound_antitone_1 (neg_le_neg h) origin_mem_unit_cone_1))

private theorem annihilator_le_shift_difference (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.exists_uniform_valuation_bound_of_is_algebraic (-t) S ≤ n) (hφ : 0 ≤ φ) : T.exists_monic_annihilator_of_commute S φ ≤ subspace_profile n t - subspace_profile n (t - φ) := by
  have sub : T.exists_uniform_valuation_bound_of_is_algebraic (-(t - φ)) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.o.pow ι) := span_power_bound_antitone_1 (by linarith) origin_mem_unit_cone_1
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone_integral_profile hn (by linarith))) ?_
  rw [subspace_profile, subspace_profile, ← relative_measure_eq_density_sub (inf_truncation_mem hn _) (inf_truncation_mem hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι)) = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-t) S) (T.exists_uniform_valuation_bound_of_is_algebraic (-(t - φ)) (T.o.pow ι)) := by
        rw [← rel_transform_eq (-t) hS (scaled_power_mem φ), scale_scale_pow, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.o.pow ι)) (T.exists_uniform_valuation_bound_of_is_algebraic (-(t - φ)) (T.o.pow ι)) :=
        T.toRelativeSubmoduleMeasure.rel_monotone_left (le_inf le ((transform_le_transform_iff (-t) hS origin_mem_unit_cone_1).2 ho)) _
    _ = _ := T.toRelativeSubmoduleMeasure.rel_eq_of_inf_eq (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tendsto_normalized_value_zero (hn : n ∈ T.L ι) :
    Tendsto (fun t => subspace_profile n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, subspace_profile n (-t) + t * Fintype.card ι = -(T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) n).toReal := fun t => by
    have hW := transform_mem_of_mem t (T.mem_valuation_subring_of_is_integral_2 ι)
    have e' : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) n = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) := by
      rw [← T.toRelativeSubmoduleMeasure.rel_inf_right _ n, inf_comm]
    rw [subspace_profile, neg_neg, e', relative_measure_eq_density_sub hW (inf_truncation_mem hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (chart_density_mono_1 hW (inf_truncation_mem hn t) inf_le_right)),
      chart_density_shift t (T.mem_valuation_subring_of_is_integral_2 ι), T.toCommensurableSublatticeFamily.map_origin_eq_zero ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem integral_bound_of_antitone (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.exists_monic_annihilator_of_commute (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.exists_monic_annihilator_of_commute (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing n :=
  integral_bound_of_antitone_1 (V := subspace_profile n) (monotone_integral_profile hn)
    (fun _ => chart_density_mono_1 hn (inf_truncation_mem hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tendsto_normalized_value_zero hn)
    (fun _ _ h => scale_transform_mono (ho _) (anti h) hφ.le) (fun t => annihilator_le_shift_difference hn (hA t) (ho t) (le t) hφ.le) int

end Ari_102.MatrixIntegral
