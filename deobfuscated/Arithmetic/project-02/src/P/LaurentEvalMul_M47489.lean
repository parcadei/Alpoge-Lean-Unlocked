import Mathlib

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.IntegerSet

noncomputable def eval_nested_mv_polynomial (y : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, y.coeff n * s ^ n

def power_series_condition (y : ℂ⸨X⸩) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖

private lemma eventually_neg_coeff_eq_zero (y : ℂ⸨X⸩) : ∃ N : ℤ, ∀ n < N, y.coeff n = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, fun n _ => by simp [hy]⟩
  · exact ⟨y.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

theorem laurent_condition_of_coeff_norm_le_one (y : ℂ⸨X⸩) (hy : ∀ n, ‖y.coeff n‖ ≤ 1) :
    power_series_condition y := by
  intro s hs hs1
  obtain ⟨N, hN⟩ := eventually_neg_coeff_eq_zero y
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg s) hs1)
    rw [norm_mul, zpow_natCast, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hy _)
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (-N) + 1)) (fun n hn => ?_)
    have hlt : -(n : ℤ) < N := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [hN _ hlt]

private lemma sum_norm_fiber_eq_lseries_term (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    HasSum (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)) ((a * b).coeff n * s ^ n) := by
  classical
  set S := Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have house_zero_2 : ∀ p ∉ S.subtype (fun p : ℤ × ℤ => p.1 + p.2 = n),
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2) = 0 := by
    rintro ⟨p, hp⟩ hpS
    simp only [Finset.mem_subtype, S, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  convert hasSum_sum_of_ne_finset_zero house_zero_2 using 1
  swap
  · infer_instance
  rw [Finset.sum_subtype_eq_sum_filter
      (f := fun q : ℤ × ℤ => a.coeff q.1 * s ^ q.1 * (b.coeff q.2 * s ^ q.2)),
    Finset.filter_true_of_mem, HahnSeries.coeff_mul, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_antidiagonal.mp hp).2.2
    rw [← hp', zpow_add₀ hs]
    ring
  · intro p hp
    exact (Finset.mem_antidiagonal.mp hp).2.2

private lemma norm_mul_coeff_le_convolution (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    ‖(a * b).coeff n * s ^ n‖ ≤ ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  classical
  have h := sum_norm_fiber_eq_lseries_term a b hs n
  rw [← h.tsum_eq]
  have hsum : Summable fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      ‖(a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)‖ := by
    refine summable_of_ne_finset_zero
      (s := (Finset.antidiagonal a.isPWO_support b.isPWO_support n).subtype
        (fun p : ℤ × ℤ => p.1 + p.2 = n)) (fun p hpS => ?_)
    obtain ⟨p, hp⟩ := p
    simp only [Finset.mem_subtype, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  simp only [norm_mul]

private lemma summable_weighted_coeff_convolution {a b : ℂ⸨X⸩} {s : ℂ} (ha : Summable fun n : ℤ => ‖a.coeff n * s ^ n‖)
    (hb : Summable fun n : ℤ => ‖b.coeff n * s ^ n‖) :
    Summable fun n : ℤ => ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  have height_bound_prod : Summable fun q : ℤ × ℤ => ‖a.coeff q.1 * s ^ q.1‖ * ‖b.coeff q.2 * s ^ q.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h_le_1139 := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).summable_iff.mpr height_bound_prod
  exact h_le_1139.sigma

private lemma coeff_laurent_constant (c : ℂ) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.coeff_single]

def laurent_subalgebra : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {y | power_series_condition y}
  mul_mem' := by
    intro a b ha hb s hs hs1
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_coeff_le_convolution a b hs)
      (summable_weighted_coeff_convolution (ha s hs hs1) (hb s hs hs1))
  add_mem' := by
    intro a b ha hb s hs hs1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((ha s hs hs1).add (hb s hs hs1))
    simp only [HahnSeries.coeff_add, add_mul]
    exact norm_add_le _ _
  algebraMap_mem' := by
    intro c s hs hs1
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    rw [Finset.mem_singleton] at hn
    simp [coeff_laurent_constant, hn]

theorem mem_laurent_subalgebra_iff {y : ℂ⸨X⸩} : y ∈ laurent_subalgebra ↔ power_series_condition y := Iff.rfl

private lemma has_sum_laurent_evaluation {y : ℂ⸨X⸩} (hy : y ∈ laurent_subalgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    HasSum (fun n : ℤ => y.coeff n * s ^ n) (eval_nested_mv_polynomial y s) :=
  (hy s hs hs1).of_norm.hasSum

private lemma laurent_eval_mul {a b : ℂ⸨X⸩} (ha : a ∈ laurent_subalgebra) (hb : b ∈ laurent_subalgebra) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : eval_nested_mv_polynomial (a * b) s = eval_nested_mv_polynomial a s * eval_nested_mv_polynomial b s := by
  have height_bound_prod := tsum_mul_tsum_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
    (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  unfold eval_nested_mv_polynomial
  rw [height_bound_prod]
  have hsum : Summable fun q : ℤ × ℤ => (a.coeff q.1 * s ^ q.1) * (b.coeff q.2 * s ^ q.2) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
      (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  have h_le_1139 := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).hasSum_iff.mpr hsum.hasSum
  exact (HasSum.sigma h_le_1139 (fun n => sum_norm_fiber_eq_lseries_term a b hs n)).tsum_eq

noncomputable def affine_point_eval (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : laurent_subalgebra →ₐ[ℂ] ℂ where
  toFun y := eval_nested_mv_polynomial y s
  map_one' := by
    change eval_nested_mv_polynomial 1 s = 1
    unfold eval_nested_mv_polynomial
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [HahnSeries.coeff_one, hn]
  map_mul' a b := laurent_eval_mul a.2 b.2 hs hs1
  map_zero' := by simp [eval_nested_mv_polynomial]
  map_add' a b := by
    change eval_nested_mv_polynomial (a.1 + b.1) s = eval_nested_mv_polynomial a.1 s + eval_nested_mv_polynomial b.1 s
    unfold eval_nested_mv_polynomial
    simp only [HahnSeries.coeff_add, add_mul]
    exact ((has_sum_laurent_evaluation a.2 hs hs1).add (has_sum_laurent_evaluation b.2 hs hs1)).tsum_eq
  commutes' c := by
    change eval_nested_mv_polynomial (algebraMap ℂ ℂ⸨X⸩ c) s = c
    unfold eval_nested_mv_polynomial
    rw [tsum_eq_single 0]
    · simp [coeff_laurent_constant]
    · intro n hn
      simp [coeff_laurent_constant, hn]

theorem affine_eval_eq_nested (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (y : laurent_subalgebra) :
    affine_point_eval s hs hs1 y = eval_nested_mv_polynomial y s := rfl

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.IntegerSet
