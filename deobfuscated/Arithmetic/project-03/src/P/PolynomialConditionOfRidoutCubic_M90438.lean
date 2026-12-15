module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

private theorem torsion_weight_eq_sum_abs_coeff {Φ : MvPolynomial (Fin 2) ℤ} {s : Finset (Fin 2 →₀ ℕ)}
    (h : Φ.support ⊆ s) : CompatibleTorsionAction Φ = ∑ m ∈ s, |(Φ.coeff m : ℝ)| := by
  unfold CompatibleTorsionAction
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem complexity_add_le (p q : MvPolynomial (Fin 2) ℤ) : CompatibleTorsionAction (p + q) ≤ CompatibleTorsionAction p + CompatibleTorsionAction q := by
  classical
  rw [torsion_weight_eq_sum_abs_coeff (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    torsion_weight_eq_sum_abs_coeff (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    torsion_weight_eq_sum_abs_coeff (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem monomial_height_le_one (s : Fin 2 →₀ ℕ) : CompatibleTorsionAction (monomial s (1 : ℤ)) ≤ 1 := by
  rw [torsion_weight_eq_sum_abs_coeff MvPolynomial.support_monomial_subset]
  simp

theorem complexity_binary_cubic_le_two : CompatibleTorsionAction (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
  have hm : ∀ i j k : Fin 2, (X i * X j * X k : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := by
    intro i j k
    simp only [X, monomial_mul, mul_one]
  rw [mul_add, hm, hm]
  refine (complexity_add_le _ _).trans ?_
  linarith [monomial_height_le_one (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1),
    monomial_height_le_one (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1)]

theorem projective_height_eq_log_radical (n : ℕ) :
    projective_height_1 (2 - 1) (n : ℤ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  unfold projective_height_1
  rw [Int.natAbs_cast, Nat.cast_prod, Real.log_prod (fun l hl => by
    exact_mod_cast (Nat.mem_primeFactors.mp hl).1.ne_zero)]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hl
  have hpos : 0 < n.factorization l := hp.factorization_pos_of_dvd hn hd
  rw [show min (2 - 1) (n.factorization l) = 1 by omega]
  simp

theorem polynomial_condition_of_ridout_cubic (hX : ridout_form_condition 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) : local_polynomial_lift_condition := by
  intro C hC t a b c ha hb hab hc h_le_2507
  have h_loc_5869 : (c : ℤ) = a + b := by exact_mod_cast hc.symm
  have hcR : (c : ℝ) = a + b := by exact_mod_cast hc.symm
  have h_mem_925 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_mem_1178 : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by rw [hcR]; linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hcop : IsCoprime (a : ℤ) (-(c : ℤ)) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hab
    exact ⟨u - v, -v, by rw [h_loc_5869]; linear_combination huv⟩
  have exi_115 : exists_partial_specialization_lift (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) = ((a * b * c : ℕ) : ℤ) := by
    simp [exists_partial_specialization_lift, h_loc_5869]
    try ring
  have eva_108 : exists_partial_specialization_lift (X 0 * X 1 * (X 0 + X 1)) (a : ℤ) (-(c : ℤ)) ≠ 0 := by
    rw [exi_115]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hmax : adic_lifting_index (a : ℤ) (-(c : ℤ)) = c := by
    unfold adic_lifting_index
    push_cast
    rw [abs_neg, abs_of_nonneg h_mem_925.le, abs_of_nonneg hcpos.le]
    exact max_eq_right (by rw [hcR]; linarith)
  have hLc : Real.log (CompatibleTorsionAction (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ)) ≤ 1 := by
    have h0 : 0 ≤ CompatibleTorsionAction (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h, complexity_binary_cubic_le_two]
  have analytic_geometry : (0 : ℝ) ≤ (C 2 3 (40 * t + 39) : ℝ) := Nat.cast_nonneg _
  have h_loc_23997 : (C 2 3 (40 * t + 39) : ℝ) * (1 + Real.log (CompatibleTorsionAction (X 0 * X 1 * (X 0 + X 1)))) ≤
      Real.log (adic_lifting_index (a : ℤ) (-(c : ℤ))) := by
    rw [hmax]
    have h2 : ((iterated_degree_bound_3 C t : ℕ) : ℝ) = 2 * (C 2 3 (40 * t + 39) : ℝ) + 8 * t + 10 := by
      simp [iterated_degree_bound_3]
    have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + Real.log (CompatibleTorsionAction (X 0 * X 1 * (X 0 + X 1) :
      MvPolynomial (Fin 2) ℤ)) ≤ 2 by linarith) analytic_geometry]
  have hk : degree_dimension_condition 2 3 (Real.sqrt 6) := Or.inr ⟨rfl, by norm_num⟩
  have main := hC 2 3 (40 * t + 39) le_rfl le_rfl (Real.sqrt 6) hk _ hX (a : ℤ) (-(c : ℤ)) hcop eva_108 h_loc_23997
  rw [hmax, exi_115, projective_height_eq_log_radical] at main
  have hβ : (1 : ℝ) / (((40 * t + 39 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) / 40 := by
    push_cast
    rw [div_div]
    congr 1
    ring
  rw [hβ] at main
  have h_loc_1568 : (0 : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.mem_primeFactors.mp hp).1.ne_zero)
  rw [← Real.log_lt_log_iff hcpos (Real.rpow_pos_of_pos h_loc_1568 _), Real.log_rpow h_loc_1568]
  have h_lt_325 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  set L := Real.log (c : ℝ)
  set R := Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ)
  set e := 1 / ((t : ℝ) + 1) with he
  set s := Real.sqrt 6 with hs
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have h_lt_1280 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_lt_624 : 2.44 < s := by nlinarith
  have h_loc_2389 : s < 2.45 := by nlinarith
  have main' : (3 - s - 2 * (e / 40)) * L < R := by
    have := main
    push_cast at this
    linarith
  have hθ : 0 < 3 - s := by linarith
  have combine_arithmetic_bounds : 0 ≤ (3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20 := by
    nlinarith [mul_le_of_le_one_left hθ.le he1]
  have weight_difference_bound : 0 ≤ e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) := by
    have : e * (3 - s) ^ 2 - 2 * (e / 40) - 2 * (e / 40) * e * (3 - s) =
        e * ((3 - s) ^ 2 - 1 / 20 - e * (3 - s) / 20) := by ring
    rw [this]
    exact mul_nonneg he0.le combine_arithmetic_bounds
  have h_loc_7839 : 0 < 1 + e * (3 - s) := by positivity
  have key : (3 - s) * L < (1 + e * (3 - s)) * R := by
    nlinarith [mul_lt_mul_of_pos_left main' h_loc_7839, mul_nonneg weight_difference_bound h_lt_325]
  rw [div_add' _ _ _ hθ.ne', div_mul_eq_mul_div, lt_div_iff₀ hθ]
  linarith

end w_arith.Roth_1
