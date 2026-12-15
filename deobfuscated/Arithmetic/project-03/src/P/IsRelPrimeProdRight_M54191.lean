module
public import P.DyadicScaleBounds_M53251
public import Q.CoeffZeroMemWeightFiltration_M94296

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

private theorem is_rel_prime_prod_right {α ι : Type*} [CommMonoid α] [DecompositionMonoid α] (x : α)
    (y : ι → α) (S : Finset ι) (hy : ∀ s ∈ S, IsRelPrime x (y s)) : IsRelPrime x (∏ s ∈ S, y s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isRelPrime_one_right
  | @insert t S htS ih =>
    rw [Finset.prod_insert htS]
    exact (hy t (Finset.mem_insert_self t S)).mul_right (ih fun s hs => hy s (Finset.mem_insert_of_mem hs))

private theorem weighted_degree_le_of_mul {σ K : Type*} [Field K] {w : σ → ℕ} {P g : MvPolynomial σ K} {D n : ℕ}
    (hP : P.IsWeightedHomogeneous w D) (hf : (P * g).IsWeightedHomogeneous w n) (h0 : P * g ≠ 0) :
    D ≤ n := by
  classical
  have hP0 : P ≠ 0 := left_ne_zero_of_mul h0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨v, wed_100⟩ := MvPolynomial.ne_zero_iff.1 hg0
  have hc0 : weightedHomogeneousComponent w (Finsupp.weight w v) g ≠ 0 := by
    intro e
    have e' := MultivariatePolynomial_2.coeff_congr_1 v e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, MultivariatePolynomial_2.coeff_zero_mem_weight_filtration] at e'
    exact wed_100 e'
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 (mul_ne_zero hP0 hc0)
  have key : (P * weightedHomogeneousComponent w (Finsupp.weight w v) g).coeff d =
      if Finsupp.weight w d = D + Finsupp.weight w v then (P * g).coeff d else 0 := by
    rw [coeff_mul, coeff_mul]
    split_ifs with h_loc_24226
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · rfl
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul, zero_mul]
        · exfalso
          apply hk
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
    · refine Finset.sum_eq_zero (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul]
        · exfalso
          apply h_loc_24226
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
      · rw [mul_zero]
  rw [key] at hd
  split_ifs at hd with h_loc_24226
  · have := hf hd
    omega
  · exact absurd rfl hd

theorem finite_prime_criterion_2 : polynomial_support_condition_23 := by
  intro p _ a b w r f h δ m _ _ eq_zero_of_rat_mul_integral hf hh hrel
  classical
  have height_ratio_le : ∀ S : Finset (Fin r), ∏ s ∈ S, h s ^ m s ∣ f := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact one_dvd f
    | @insert t S htS ih =>
      rw [Finset.prod_insert htS]
      refine IsRelPrime.mul_dvd ?_ (hh t).2 ih
      refine is_rel_prime_prod_right _ _ _ (fun s hs => ?_)
      have polynomial_criterion_of_level_bounds : t ≠ s := fun e => htS (e ▸ hs)
      exact (hrel polynomial_criterion_of_level_bounds).pow_left.pow_right
  obtain ⟨g, hg⟩ := height_ratio_le Finset.univ
  have hP : (∏ s, h s ^ m s).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (∑ s, δ s * m s) :=
    IsWeightedHomogeneous.prod Finset.univ (fun s => h s ^ m s) (fun s => δ s * m s) (fun s _ => by
      have := ((hh s).1).pow (m s)
      rwa [smul_eq_mul, mul_comm] at this)
  rw [hg] at hf eq_zero_of_rat_mul_integral
  exact weighted_degree_le_of_mul hP hf eq_zero_of_rat_mul_integral

end w_arith.Roth_1.NaturalScalarFamilyCondition
