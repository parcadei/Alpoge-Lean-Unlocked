module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

namespace w_arith.Roth_1
open MvPolynomial

theorem multivariate_polynomial_estimate_16 : prime_pow_dvd_eval_one_zero_condition := by
  intro d F x y l k hF hxy _hl hy h_loc_25091
  have key : y ∣ exists_partial_specialization_lift F x y - x ^ d * exists_partial_specialization_lift F 1 0 := by
    unfold exists_partial_specialization_lift
    rw [eval_eq', eval_eq', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hd : s 0 + s 1 = d := by
      have h := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at h
      simpa using h
    rcases Nat.eq_zero_or_pos (s 1) with h1 | h1
    · have h0 : d = s 0 := by omega
      rw [h1, h0]
      simp only [pow_zero]
      exact ⟨0, by ring⟩
    · obtain ⟨j, hj⟩ : ∃ j, s 1 = j + 1 := ⟨s 1 - 1, by omega⟩
      rw [hj]
      exact ⟨F.coeff s * x ^ s 0 * y ^ j, by ring⟩
  have hc : IsCoprime ((l : ℤ) ^ k) (x ^ d) := (hxy.of_isCoprime_of_dvd_right hy).symm.pow_right
  have h3 := dvd_sub h_loc_25091 (hy.trans key)
  rw [sub_sub_cancel] at h3
  exact hc.dvd_of_dvd_mul_left h3

end w_arith.Roth_1
