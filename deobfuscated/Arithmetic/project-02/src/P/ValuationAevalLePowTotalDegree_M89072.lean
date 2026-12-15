module
public import P.LocalProfileEqReduction_M71243
public import P.PolynomialReconstructionConditions_M79224
public import P.DerivationCharPowEqZero_M10417
public import P.CoeffLeDegreeOfNonneg_M60464

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem index_eq_of_valuation_close {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : PadicComplexValuation k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem valuation_aeval_le_pow_total_degree (P : PadicComplexValuation k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem PolynomialDegreeParameters.DistinctSpecializationData.power_span_polynomial_bound {σ : ValuativeRankOneBounds} {β : PolynomialDegreeParameters σ} {ξ : K} {sec : σ.FilteredRationalSection → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.DistinctSpecializationData ξ sec π a) (hξ : valuation_tuple_condition k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ power_span_1 k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, valuation_scalar_value k (aeval ξ π) (local_rational_function (aeval ξ π) (a i)
      (f / rat_func_derivation k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with h_arg_6956
  have ht : valuation_tuple_condition k t := h.valuation_growth_of_transcendental
  have hD : rat_func_derivation k ξ t ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 ht
  have exc_101 : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have h_loc_11380 : ∀ P : PadicComplexValuation k K, relative_derivation_at k t P = relative_derivation_at k ξ P + P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k ξ t) := fun P => by
    have := congrArg (fun D : Isr_100 k K => D P) (relative_derivation_change hξ ht)
    simpa only [Finsupp.add_apply, local_order_eq_valuation_exponent] using this
  have hf' : f ∈ galois_double_theta_translate (((p + 1 : ℕ) : ℤ) • relative_derivation_at k ξ) := hf
  have hq : ∀ P : PadicComplexValuation k K, P.1 (f / rat_func_derivation k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * relative_derivation_at k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | eq_zero_of_rat_mul_integral
    · simp
    have ten_101 : (rat_func_derivation k ξ t ^ (p + 1))⁻¹ = rat_func_derivation k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have eva_108 : (rat_func_derivation k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (f / rat_func_derivation k ξ t ^ (p + 1)) = P.valuation_pow_degree_le_of_total_degree_le f - ((p : ℤ) + 1) * P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k ξ t) := by
      rw [div_eq_mul_inv, P.valuation_exponent_mul eq_zero_of_rat_mul_integral eva_108, ten_101, P.valuation_exponent_zpow_1]; push_cast; ring
    have hfP := (mem_divisor_space_iff_2 eq_zero_of_rat_mul_integral).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.valuation_eq_exp_neg_valuation_exponent (div_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ hD)), WithZero.exp_le_exp, h_loc_11950, h_loc_11380 P]
    nlinarith [hfP]
  set g := f / rat_func_derivation k ξ t ^ (p + 1) * aeval t E with h_arg_10410
  have h_loc_9252 : ∀ P : PadicComplexValuation k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (relative_derivation_at k t P) := by
    intro P hP
    rw [h_arg_10410, map_mul]
    by_cases h_loc_5188 : P.1 ξ ≤ 1
    · have h0 : relative_derivation_at k t P = 0 := by rw [valuation_expansion_eq ht]; exact h.aeval_unramified_of_derivations_eq_zero P h_loc_5188 hP
      have number_field_polynomial_4 : P.1 (aeval t E) ≤ 1 := valuation_aeval_le_one_of_le_one_1 P (valuation_aeval_le_one_of_le_one_1 P h_loc_5188 π) E
      have h_loc_17231 := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at h_loc_17231
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' h_loc_17231 number_field_polynomial_4
    · obtain ⟨-, exists_weighted_homogeneous_monic_relation⟩ := h.infinity P h_loc_5188
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.valuation_pow_degree_le_of_total_degree_le t : ℤ) : k) ≠ 0 := by rw [exists_weighted_homogeneous_monic_relation]; push_cast; exact neg_ne_zero.2 hd
      have hW : relative_derivation_at k t P = -(β.d : ℤ) - 1 := by
        rw [valuation_expansion_eq ht, order_at_place, (valuation_derivative_eq_sub_one P htne hn).2, exists_weighted_homogeneous_monic_relation]
      have h_loc_24243 : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        valuation_aeval_le_pow_total_degree P (Int.natCast_nonneg _) (by rw [P.valuation_eq_exp_neg_valuation_exponent htne, exists_weighted_homogeneous_monic_relation, neg_neg]) hE
      refine (mul_le_mul' (hq P) h_loc_24243).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, local_rational_function t (a i) g ∈ valuation_algebra_map k K := fun i =>
    mem_valuation_algebra_of_finite_exceptions ((finite_valuation_ne_one (exc_101 (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [local_rational_function, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, local_rational_function t (a i) g) ∈ valuation_algebra_map k K := Submodule.sum_mem _ fun i _ => hmem i
  have h_mem_588 : ((fun _ => g) - ∑ i, local_rational_function t (a i) g) ∈ period_map_absolute_value_bound (relative_derivation_at k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [local_rational_function, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (index_eq_of_valuation_close h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [local_rational_function, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [local_rational_function, hP i, ↓reduceIte], sub_zero]
      exact h_loc_9252 P hP
  have key := valuation_scalar_value_sub ht (constant_mem_valuation_algebra g) hsum
  rw [valuation_scalar_value_eq_zero ht h_mem_588, valuation_scalar_const ht] at key
  rw [← valuation_scalar_value_sum ht _ fun i _ => hmem i]
  linear_combination key

end w_arith.scalar_extension_condition_1
