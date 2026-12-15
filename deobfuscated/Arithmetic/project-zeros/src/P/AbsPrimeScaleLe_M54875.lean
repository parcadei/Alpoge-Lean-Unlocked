module

public import P.TsumPrimesEqTsumIte_M23175

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology Set

theorem abs_prime_scale_le {y t : ℝ} (hy0 : 0 ≤ y) (field_condition_of_dehomogenization_1 : y ≤ rexp t) (ht : 0 ≤ t) :
    |prime_scale_1 y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [prime_scale_on_unit_interval hy0 hy1, abs_le]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have h_loc_24111 : y ^ 4 ≤ y ^ 3 := by nlinarith
    have h21 : y ^ 2 ≤ y := by nlinarith
    constructor <;> nlinarith
  · rw [prime_scale_of_one_le hy1.le]
    have hlo_200 : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlt : Real.log y ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log (by linarith) field_condition_of_dehomogenization_1
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem tsum_primes_eq_sum_filter {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [tsum_primes_eq_tsum_ite_1 fun n => a n * G n]
  refine tsum_eq_sum fun n hn => ?_
  have h : a n = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  simp [h]

end com_125
