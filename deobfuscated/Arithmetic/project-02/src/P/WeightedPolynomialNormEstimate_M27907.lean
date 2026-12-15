import P.ExpBoundOfScaleSeparation_M28458

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

namespace PolynomialValuations_4

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem weighted_polynomial_norm_estimate (H : TaylorValuationEstimates β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * pow_dvd_of_mem_sup_span (hom_100 β) (exists_valuation_extension_adjoin b r) 0 ρ := by
  have hsplit := partial_fraction_numerator_partition b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set h_loc_3409 := ∏ j ∈ I, (X - C (b j)) with h_loc_10403
  set h_loc_23432 := ∏ j ∈ O, (X - C (b j)) with h_arg_6640
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | h_loc_5459
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (vanishing_bound_nonneg H _)
  have h_loc_17787 : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have h_loc_21958 : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 h_loc_5459
  have combine_arithmetic_bounds : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (h_loc_17787 j hj).le, prod_const]
  have h_loc_11891 : pow_dvd_of_mem_sup_span (hom_100 β) h_loc_3409 0 ρ = ρ ^ I.card := by rw [valuation_polynomial_product_formula H b I, combine_arithmetic_bounds]
  have h_loc_14378 : pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [valuation_polynomial_product_formula H b O]
    exact prod_congr rfl fun j hj => max_eq_right (h_loc_21958 j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := by
    rw [valuation_polynomial_product_formula H b O]
  rw [combine_arithmetic_bounds, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ := by
    have h := exp_bound_of_scale_separation H P (I.card - 1)
    rwa [hP, coeff_partial_fraction_top b r I h_loc_5459] at h
  have hF0 := vanishing_bound_nonneg H (exists_valuation_extension_adjoin b r)
  have h_loc_3051 := vanishing_bound_nonneg H h_loc_23432
  have hP0 := vanishing_bound_nonneg H P
  have hlo_102 : pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ ≤ pow_dvd_of_mem_sup_span (hom_100 β) (exists_valuation_extension_adjoin b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have hlo_118 := vanishing_bound_nonneg H R
    have hPQ : pow_dvd_of_mem_sup_span (hom_100 β) (P * h_loc_23432) 0 ρ = pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ :=
      H.mul _ _
    have matrix_submodule_condition_23 : pow_dvd_of_mem_sup_span (hom_100 β) (R * h_loc_3409) 0 ρ = pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, h_loc_11891]
    have h_loc_19995 : P * h_loc_23432 = exists_valuation_extension_adjoin b r - R * h_loc_3409 := by rw [hsplit]; ring
    have h_loc_9570 : R * h_loc_3409 = exists_valuation_extension_adjoin b r - P * h_loc_23432 := by rw [hsplit]; ring
    have h1 := local_multiplicity_comparison H (exists_valuation_extension_adjoin b r) (R * h_loc_3409)
    rw [← h_loc_19995, hPQ, matrix_submodule_condition_23] at h1
    have h2 := local_multiplicity_comparison H (exists_valuation_extension_adjoin b r) (P * h_loc_23432)
    rw [← h_loc_9570, hPQ, matrix_submodule_condition_23, max_eq_right hlt.le] at h2
    have h_le_2343 :
        pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ * ρ ^ I.card ≤ pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := h2
    have h_le_746 :
        pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ ≤ pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have height_bound_prod : 0 < pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := lt_of_le_of_lt hF0 hlt
    have h_loc_24413 : 0 < pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ = 0 := le_antisymm h hlo_118
      rw [h0, zero_mul] at h_le_746
      linarith
    have h_loc_7162 : 0 < pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at height_bound_prod
      exact lt_irrefl _ height_bound_prod
    have h_loc_18737 : 0 < pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ = 0 := le_antisymm h h_loc_3051
      rw [h0, mul_zero] at height_bound_prod
      exact lt_irrefl _ height_bound_prod
    have hex := valuation_eval_eq_coefficient_valuation H P
    set eventually_eq_of_equal_invariants := Nat.find hex with h_arg_4444
    have hj0 : (β (P.coeff eventually_eq_of_equal_invariants) : ℝ) * ρ ^ eventually_eq_of_equal_invariants = pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ := Nat.find_spec hex
    have stable_subspace_of_commuting_span : ∀ i < eventually_eq_of_equal_invariants, (β (P.coeff i) : ℝ) * ρ ^ i < pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (exp_bound_of_scale_separation H P i) (Nat.find_min hex hi)
    have h_ne_zero_365 : eventually_eq_of_equal_invariants < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff eventually_eq_of_equal_invariants = 0 := coeff_partial_fraction_eq_zero b r I eventually_eq_of_equal_invariants h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (exists_valuation_extension_adjoin b r).coeff eventually_eq_of_equal_invariants = P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0 +
        ((∑ x ∈ (antidiagonal eventually_eq_of_equal_invariants).erase (eventually_eq_of_equal_invariants, 0), P.coeff x.1 * h_loc_23432.coeff x.2) +
          (R * h_loc_3409).coeff eventually_eq_of_equal_invariants) := by
      rw [hsplit, coeff_add, coeff_mul P h_loc_23432,
        ← add_sum_erase _ _ (show (eventually_eq_of_equal_invariants, 0) ∈ antidiagonal eventually_eq_of_equal_invariants from mem_antidiagonal.2 (add_zero eventually_eq_of_equal_invariants))]
      ring
    have h_loc_431 : 0 < ρ ^ eventually_eq_of_equal_invariants := pow_pos hρ _
    have hc1 : (β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) : ℝ) * ρ ^ eventually_eq_of_equal_invariants =
        pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := by
      rw [map_mul, NNReal.coe_mul, h_arg_6640, witt_prod_coeff_zero, ← h_loc_14378, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ eventually_eq_of_equal_invariants < pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ →
        β y < β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy h_loc_431.le
    have h_lt_357 : 0 < β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal eventually_eq_of_equal_invariants).erase (eventually_eq_of_equal_invariants, 0), P.coeff x.1 * h_loc_23432.coeff x.2) <
        β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
      apply Valuation.map_sum_lt' _ h_lt_357
      intro x hx
      apply hbound
      obtain ⟨eva_108, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < eventually_eq_of_equal_invariants := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at eva_108 hsum ⊢
        omega
      have e : ρ ^ eventually_eq_of_equal_invariants = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := stable_subspace_of_commuting_span x.1 hx1
      have h2 := exp_bound_of_scale_separation H h_loc_23432 x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (h_loc_23432.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_loc_23432.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := mul_lt_mul_of_pos_right h1 h_loc_18737
    have hB : β ((R * h_loc_3409).coeff eventually_eq_of_equal_invariants) < β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ h_lt_357
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ eventually_eq_of_equal_invariants = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := exp_bound_of_scale_separation H R x.1
      have h2 : (β (h_loc_3409.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        weighted_coeff_prod_lt_radius_pow H hρ b I h_loc_17787 x.2 hx2
      have hn : 0 ≤ (β (h_loc_3409.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (h_loc_3409.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (h_loc_3409.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ * ((β (h_loc_3409.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < pow_dvd_of_mem_sup_span (hom_100 β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 h_loc_24413
        _ ≤ pow_dvd_of_mem_sup_span (hom_100 β) P 0 ρ * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ := h_le_2343
    have hfr : β ((exists_valuation_extension_adjoin b r).coeff eventually_eq_of_equal_invariants) = β (P.coeff eventually_eq_of_equal_invariants * h_loc_23432.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := exp_bound_of_scale_separation H (exists_valuation_extension_adjoin b r) eventually_eq_of_equal_invariants
    rw [hfr, hc1] at hlast
    linarith
  have ten_101 : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [ten_101]
  have hS' := mul_le_mul_of_nonneg_right hS h_loc_3051
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [hlo_102])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * pow_dvd_of_mem_sup_span (hom_100 β) h_loc_23432 0 ρ) := by ring
    _ ≤ ρ * pow_dvd_of_mem_sup_span (hom_100 β) (exists_valuation_extension_adjoin b r) 0 ρ := hk'

end PolynomialValuations_4

open PolynomialValuations_4 in
theorem absolute_value_valuation_bound_1 : valuation_restriction := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := weighted_polynomial_norm_estimate H0 hρ (fun i => b i - c) r
  rw [local_norm_eq_taylor_norm Hc H0, taylor_partial_fraction_numerator]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end w_arith.ValuedFieldExtensions_5.Val
