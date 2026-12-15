module

public import P.Core_M91773
import P.ValuationMonomialLtComparison_M68443

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.MatrixIntegral
open Closed_1 valuation_descent

theorem antitone_negative_indicator {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_of_shift_difference_1 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have is_integral_of_jet_coordinates : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub is_integral_of_jet_coordinates) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) is_integral_of_jet_coordinates, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have constant_arity_term := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top constant_arity_term
  linarith

theorem integral_bound_of_antitone_1 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_of_shift_difference_1 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_negative_indicator hm).intervalIntegrable,
    integral_step_eq_sum_1 hc' hc (antitone_negative_indicator hm), intervalIntegral.integral_div]
  linarith

variable {T : Closed_1} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def subspace_profile (n : T.Sub ι) (t : ℝ) : ℝ := T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.o.pow ι))

private theorem inf_truncation_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (transform_mem_of_mem t (T.mem_valuation_subring_of_is_integral_2 ι))

private theorem monotone_integral_profile (hn : n ∈ T.L ι) : Monotone (subspace_profile n) := fun _ _ h =>
  chart_density_mono_1 (inf_truncation_mem hn _) (inf_truncation_mem hn _) (inf_le_inf_left n (span_power_bound_antitone_1 (neg_le_neg h) origin_mem_unit_cone_1))

private theorem annihilator_le_shift_difference (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.exists_uniform_valuation_bound_of_is_algebraic (-t) S ≤ n) (hφ : 0 ≤ φ) : T.exists_monic_annihilator_of_commute S φ ≤ subspace_profile n t - subspace_profile n (t - φ) := by
  have low : T.exists_uniform_valuation_bound_of_is_algebraic (-(t - φ)) (T.o.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.o.pow ι) := span_power_bound_antitone_1 (by linarith) origin_mem_unit_cone_1
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone_integral_profile hn (sub_le_self t hφ))) ?_
  rw [subspace_profile, subspace_profile, ← relative_measure_eq_density_sub (inf_truncation_mem hn _) (inf_truncation_mem hn _) (inf_le_inf_left n low),
    ← rel_transform_eq (-t) hS (scaled_power_mem φ), scale_scale_pow, show -t + φ = -(t - φ) by ring]
  refine (T.rel_monotone_left (le_inf le ((transform_le_transform_iff _ hS origin_mem_unit_cone_1).2 ho)) _).trans_eq (T.rel_eq_of_inf_eq ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_normalized_value_zero (hn : n ∈ T.L ι) :
    Tendsto (fun t => subspace_profile n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := transform_mem_of_mem t (T.mem_valuation_subring_of_is_integral_2 ι)
    rw [Function.comp_apply, ← T.rel_inf_right, inf_comm, relative_measure_eq_density_sub ht (inf_truncation_mem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (chart_density_mono_1 ht (inf_truncation_mem hn t) inf_le_right)), chart_density_shift t (T.mem_valuation_subring_of_is_integral_2 ι),
      CommensurableSublatticeFamily.map_origin_eq_zero, subspace_profile, neg_neg]
    ring

theorem integral_bound_of_antitone (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.exists_uniform_valuation_bound_of_is_algebraic (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.exists_monic_annihilator_of_commute (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.exists_monic_annihilator_of_commute (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing n :=
  integral_bound_of_antitone_1 (monotone_integral_profile hn) (fun _ => chart_density_mono_1 hn (inf_truncation_mem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_normalized_value_zero hn) (fun x _ h => scale_transform_mono (ho x) (anti h) hφ.le)
    (fun b => annihilator_le_shift_difference hn (hA b) (ho b) (le b) hφ.le) int

end Ari_102.MatrixIntegral
