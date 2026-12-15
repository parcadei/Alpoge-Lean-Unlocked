import P.ExistsRationalShiftDiagonal_M83051
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place_1 k F)

private theorem exists_factor_of_positive_product_order (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) (s : Multiset k)
    (h : P.finrank_le_sum_local_contributions 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.neighborhood_condition_prod hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.finrank_le_sum_local_contributions 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', h_arg_12339, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le (a - algebraMap k F r) = 0 := by
        have h1 : P.finrank_le_sum_local_contributions 0 (a - algebraMap k F r) := P.local_bound_sub hM hA ha (P.constant_regular_at_place hC r)
        rw [P.filtration_iff_le_valuation h0] at h1
        have h2 : ¬ (1 ≤ P.valuation_pow_degree_le_of_total_degree_le (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, h_loc_11950, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem h_arg_12339, hr'⟩

private theorem exists_constant_sub_order_pos (hN : nonconstant_transcendental_and_finite_extension) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    (hR : intermediate_field_polynomial_principle) {a : F} (ha : P.finrank_le_sum_local_contributions 0 a) : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : IsCurveFunctionField k F).is_alg_closed
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra szp_100
    push Not at szp_100
    exact P.ne_top (eq_top_iff.mpr fun x _ => szp_100 x)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have h_le_4266 : P.valuation_pow_degree_le_of_total_degree_le b < 0 := by
    have h1 : ¬ P.finrank_le_sum_local_contributions 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.filtration_iff_le_valuation analytic_polynomial_condition_of_special_linear] at h1
    omega
  set t := b⁻¹ with ht
  have exc_101 : t ≠ 0 := inv_ne_zero analytic_polynomial_condition_of_special_linear
  have h_le_6622 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le t := by
    rw [P.valuation_exponent_inv_3 hM analytic_polynomial_condition_of_special_linear]
    omega
  have denominator_mul_height_le_prod : t * b = 1 := inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear
  let S := Algebra.adjoin k ({a} : Set F)
  let intermediate_field_polynomial_condition_22 : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.coefficient_map_eq }
  have hSR : S ≤ intermediate_field_polynomial_condition_22 := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have h_le_1985 : ∀ s : S, P.finrank_le_sum_local_contributions 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have h_loc_23492 : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := h_loc_23492
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have hlo_102 : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have h_loc_5629 : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have combine_arithmetic_bounds : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel combine_arithmetic_bounds]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [denominator_mul_height_le_prod, one_pow, mul_one]
    rw [Finset.sum_congr rfl h_loc_5629] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [denominator_mul_height_le_prod, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.finrank_le_sum_local_contributions 1 (p.leadingCoeff : F) := by
    rw [hlo_102]
    refine P.local_bound_neg hM (P.local_bound_sum hA _ 1 _ fun i hi => ?_)
    have combine_arithmetic_bounds : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.finrank_le_sum_local_contributions 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.valuation_exponent_pow hM exc_101]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast combine_arithmetic_bounds
      nlinarith
    simpa using P.place_bound_const_mul hM (h_le_1985 (p.coeff i)) htp
  have h_loc_5485 : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := h_loc_5485
  have h_ne_zero_311 : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_ne_zero_311 (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have height_bound_prod : P.finrank_le_sum_local_contributions 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.finrank_le_sum_local_contributions 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.valuation_mul_constant hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := exists_factor_of_positive_product_order P hM hA hC ha _ height_bound_prod
  exact ⟨r, hr⟩

theorem polynomial_valuation_comparison : valued_extension_integrality_condition := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c) := exists_constant_sub_order_pos P hN hM hA hC hR ha
  simp only [Place_1.val, h, dite_true]
  exact Classical.choose_spec h

end w_arith.IntermediateFieldIndependence_2
