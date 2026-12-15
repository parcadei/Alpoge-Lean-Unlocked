module
public import P.PrimeEstimateOfTableBound_M18976

@[expose] public section

noncomputable section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace prime_degree_condition_1

open Polynomial AbcStatement_1

def extend_polynomial_hom (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem extend_polynomial_separable (k : ℕ) : ((extend_polynomial_hom k).map (Int.castRingHom ℚ)).Separable := by
  have h : (extend_polynomial_hom k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [extend_polynomial_hom, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem nat_degree_extend_polynomial (k : ℕ) : (extend_polynomial_hom k).natDegree = k := by
  rw [extend_polynomial_hom, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem prod_range_eq_prod_interval (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem eval_extend_polynomial (n k : ℕ) :
    (extend_polynomial_hom k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← prod_range_eq_prod_interval, extend_polynomial_hom, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem one_le_natural_radical (m : ℕ) : (1 : ℝ) ≤ (naturalRadical_1 m : ℝ) := by
  have h : 0 < naturalRadical_1 m := by
    unfold naturalRadical_1
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end prime_degree_condition_1

open prime_degree_condition_1

theorem prime_degree_bound_4 : prime_degree_condition_1 := by
  intro hCoeff R hR k hk j n hn
  have h_loc_1568 := one_le_natural_radical (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with valuation_condition_of_analytic_hypotheses | valuation_condition_of_analytic_hypotheses
  · have val_151 : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have hlo_118 : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have form_nonneg_of_mem : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have com_102 : (extend_polynomial_hom k).eval (n : ℤ) ≠ 0 := by
      rw [eval_extend_polynomial]; exact_mod_cast hpos.ne'
    have exists_weighted_homogeneous_monic_relation : 2 ≤ (extend_polynomial_hom k).natDegree := by rw [nat_degree_extend_polynomial]; exact valuation_condition_of_analytic_hypotheses
    have h := hR (extend_polynomial_hom k) (extend_polynomial_separable k) exists_weighted_homogeneous_monic_relation (Nat.factorial (k + 1))
      (hCoeff k) j n form_nonneg_of_mem com_102
    rw [eval_extend_polynomial, Int.natAbs_natCast, nat_degree_extend_polynomial] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
