import P.ExistsGeometricBoundOfGenerators_M55803

namespace w_arith.SearchHeights_1

namespace polynomial_subspace_growth

open MvPolynomial Finset

variable {K : Type} [Field K]

theorem finsupp_fin_one_ext {m m' : Fin 1 →₀ ℕ} (h : m 0 = m' 0) : m = m' :=
  Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; exact h

theorem valuation_sum_le_bound_1 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aeval_eq_sum_of_support_subset (H : MvPolynomial (Fin 1) ℤ) (α : K) :
    aeval (fun _ => α) H = ∑ m ∈ H.support, (H.coeff m : K) * α ^ (m 0) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  simp

variable [CharZero K] (H : MvPolynomial (Fin 1) ℤ) (α : K) (scaled_root_bound : aeval (fun _ => α) H = 0)
  {m : Fin 1 →₀ ℕ} (hm : m ∈ H.support) (hmax : ∀ m' ∈ H.support, m' 0 ≤ m 0)
include scaled_root_bound hm hmax

omit [CharZero K] hmax in
theorem lead_mul_upper_triangular :
    (H.coeff m : K) * α ^ (m 0) = -∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) := by
  rw [aeval_eq_sum_of_support_subset, ← Finset.add_sum_erase _ _ hm] at scaled_root_bound
  exact eq_neg_of_add_eq_zero_left scaled_root_bound

omit scaled_root_bound hm in
theorem exponent_lt_of_mem_support_erase {m' : Fin 1 →₀ ℕ} (h : m' ∈ H.support.erase m) : m' 0 < m 0 :=
  lt_of_le_of_ne (hmax m' (Finset.mem_of_mem_erase h)) fun e =>
    Finset.ne_of_mem_erase h (finsupp_fin_one_ext e)

theorem flag_rank_pos : 0 < m 0 := by
  by_contra h0
  have hz : ∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) = 0 :=
    Finset.sum_eq_zero fun m' h => absurd (exponent_lt_of_mem_support_erase H hmax h) (by omega)
  have := lead_mul_upper_triangular H α scaled_root_bound hm
  rw [hz, neg_zero, show m 0 = 0 by omega, pow_zero, mul_one, Int.cast_eq_zero] at this
  exact (MvPolynomial.mem_support_iff.1 hm) this

theorem coeff_mul_max_le_sum_abs_coeff (v : AbsoluteValue K ℝ) (wed_100 : ∀ z : ℤ, v z = |(z : ℝ)|) :
    |(H.coeff m : ℝ)| * max (v α) 1 ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| := by
  have hc : |(H.coeff m : ℝ)| ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| :=
    Finset.single_le_sum (f := fun m' => |(H.coeff m' : ℝ)|) (fun _ _ => abs_nonneg _) hm
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hc
  rw [max_eq_left h.le]
  have hpos := flag_rank_pos H α scaled_root_bound hm hmax
  have key : |(H.coeff m : ℝ)| * v α ^ (m 0) ≤
      (∑ m' ∈ H.support, |(H.coeff m' : ℝ)| - |(H.coeff m : ℝ)|) * v α ^ (m 0 - 1) := by
    have e := congrArg v (lead_mul_upper_triangular H α scaled_root_bound hm)
    rw [map_mul, map_pow, wed_100, AbsoluteValue.map_neg] at e
    rw [e, ← Finset.sum_erase_eq_sub hm, Finset.sum_mul]
    refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun m' h' => ?_)
    rw [map_mul, map_pow, wed_100]
    have := exponent_lt_of_mem_support_erase H hmax h'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (abs_nonneg _)
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  have := le_of_mul_le_mul_right (calc
    (|(H.coeff m : ℝ)| * v α) * v α ^ (m 0 - 1) = |(H.coeff m : ℝ)| * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ _ := key) hT
  linarith [abs_nonneg (H.coeff m : ℝ)]

theorem coeff_mul_max_le_one (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (wed_100 : ∀ z : ℤ, v z ≤ 1) : v (H.coeff m : K) * max (v α) 1 ≤ 1 := by
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact wed_100 _
  rw [max_eq_left h.le]
  have hpos := flag_rank_pos H α scaled_root_bound hm hmax
  have key : v (H.coeff m : K) * v α ^ (m 0) ≤ v α ^ (m 0 - 1) := by
    have e := congrArg v (lead_mul_upper_triangular H α scaled_root_bound hm)
    rw [map_mul, map_pow, AbsoluteValue.map_neg] at e
    rw [e]
    refine valuation_sum_le_bound_1 v hna _ _ (pow_nonneg (v.nonneg _) _) fun m' h' => ?_
    rw [map_mul, map_pow]
    have := exponent_lt_of_mem_support_erase H hmax h'
    calc v (H.coeff m' : K) * v α ^ (m' 0) ≤ 1 * v α ^ (m 0 - 1) :=
          mul_le_mul (wed_100 _) (pow_le_pow_right₀ h.le (by omega)) (pow_nonneg (v.nonneg _) _) zero_le_one
      _ = v α ^ (m 0 - 1) := one_mul _
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  exact le_of_mul_le_mul_right (calc
    (v (H.coeff m : K) * v α) * v α ^ (m 0 - 1) = v (H.coeff m : K) * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ v α ^ (m 0 - 1) := key
    _ = 1 * v α ^ (m 0 - 1) := (one_mul _).symm) hT

end polynomial_subspace_growth

end w_arith.SearchHeights_1
