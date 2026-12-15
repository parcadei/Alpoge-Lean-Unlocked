module

public import P.IntegralWeightedProfileSub_M44321
public import P.IntegrableExpSumMulLipschitz_M04411
public import P.AbsPrimeScaleLe_M54875

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField


theorem exists_lipschitz_weighted_sequence {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (weighted_sequence_sum a α) (Set.Ici 0) :=
  ⟨2, (lipschitz_weighted_sequence_sum ha ha' hα hα').lipschitzOnWith⟩

theorem laplace_real_sequence_profile {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (weighted_sequence_sum a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [integrable_weighted_profile ha ha' hs, integral_weighted_profile_sub ha ha' hs,
    laplace_truncated_weighted_sum ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem profile_log_prime_series_error {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |real_sequence_profile a α (Real.log x') - real_sequence_profile a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (prime_scale_1 (x / p) / x - prime_scale_1 (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [profile_log_sub_eq_prime_sum ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem real_sequence_profile_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    real_sequence_profile (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, real_sequence_profile (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (weighted_sequence_sum (a i) (α i)) := fun i =>
    lipschitz_weighted_sequence_sum (ha i) (ha' i) (hα i) (hα' i)
  unfold real_sequence_profile
  rw [show weighted_sequence_sum (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, weighted_sequence_sum (a i) (α i) v from
    funext fun v => weighted_sequence_sum_finset_sum s a α v]
  exact exp_transform_finset_sum s (fun k => by fin_cases k <;> norm_num) hL ht

theorem profile_exp_decay_of_finite_support {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |real_sequence_profile a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨real_sequence_profile a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (prime_scale_1 (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have exc_101 : 0 ≤ t := by linarith
  have local_valuation_transfer_of_variable_family := profile_log_sub_eq_prime_sum ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp exc_101)
  rw [Real.log_one, Real.log_exp] at local_valuation_transfer_of_variable_family
  have polynomial_criterion_of_level_bounds : ∑' p : Nat.Primes, a p * Real.log p * (prime_scale_1 (1 / p) / 1 -
      prime_scale_1 (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (prime_scale_1 (1 / n) / 1 -
        prime_scale_1 (rexp t / n) / rexp t)) else 0 := by
    rw [← tsum_primes_eq_sum_filter hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (prime_scale_1 (1 / n) / 1 -
      prime_scale_1 (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (prime_scale_1 (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (prime_scale_1 (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [polynomial_criterion_of_level_bounds, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at local_valuation_transfer_of_variable_family
  have hS : real_sequence_profile a 0 t - (real_sequence_profile a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (prime_scale_1 (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (prime_scale_1 (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have field_condition_of_dehomogenization_1 : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := abs_prime_scale_le            hy0 field_condition_of_dehomogenization_1 exc_101
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have harnack_imaginary_part : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|prime_scale_1 (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) exc_101) (Real.exp_pos _).le

end com_125
