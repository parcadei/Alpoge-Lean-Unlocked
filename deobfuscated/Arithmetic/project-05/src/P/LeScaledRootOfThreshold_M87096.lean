module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace finite_evaluation_condition

theorem le_scaled_root_of_threshold (r : ℕ) {M : ℕ} (hM : 1 ≤ M) {p : ℕ} (hp : 1 ≤ p) :
    (r : ℝ) ≤ (if p < (r + 1) ^ M then ((r : ℝ) + 1) else 1) * (p : ℝ) ^ (1 / (M : ℝ)) := by
  have hε : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / (M : ℝ)) := Real.one_le_rpow (by exact_mod_cast hp) hε
  split_ifs with h
  · calc (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ = ((r : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((r : ℝ) + 1) * (p : ℝ) ^ (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
  · rw [one_mul]
    have hle : (((r + 1) ^ M : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast not_lt.1 h
    have first_period_eq : M ≠ 0 := by omega
    calc (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ = (((r : ℝ) + 1) ^ M) ^ (1 / (M : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) first_period_eq]
      _ = (((r + 1) ^ M : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by push_cast; rfl
      _ ≤ (p : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_le_rpow (by positivity) hle hε

end finite_evaluation_condition

open finite_evaluation_condition in
theorem finite_evaluation : finite_evaluation_condition := by
  intro r M n hM hn
  set T : ℕ := (r + 1) ^ M with hT
  set s := n.primeFactors with hs
  have hε : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hc1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hpos : ∀ p ∈ s, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have height_bound_prod : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h_mem_2236 : ∏ p ∈ s, (p : ℝ) ^ (1 / (M : ℝ)) ≤ (n : ℝ) ^ (1 / (M : ℝ)) := by
    rw [Real.finsetProd_rpow s _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) height_bound_prod hε
  have hcard : (s.filter (fun p : ℕ => p < T)).card ≤ T := by
    calc (s.filter (fun p : ℕ => p < T)).card ≤ (Finset.range T).card := by
          refine Finset.card_le_card fun p hp => ?_
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.2 hp.2
      _ = T := Finset.card_range _
  have hfac : ∏ p ∈ s, (if p < T then ((r : ℝ) + 1) else 1) ≤ (two_parameter_polynomial_degree_bound r M : ℝ) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, two_parameter_polynomial_degree_bound]
    push_cast
    exact pow_le_pow_right₀ hc1 hcard
  calc (r : ℝ) ^ s.card = ∏ p ∈ s, (r : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, ((if p < T then ((r : ℝ) + 1) else 1) * (p : ℝ) ^ (1 / (M : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg r)
          (fun p hp => le_scaled_root_of_threshold r hM (hpos p hp))
    _ = (∏ p ∈ s, (if p < T then ((r : ℝ) + 1) else 1)) * ∏ p ∈ s, (p : ℝ) ^ (1 / (M : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ (two_parameter_polynomial_degree_bound r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ)) :=
        mul_le_mul hfac h_mem_2236 (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (Nat.cast_nonneg _)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
