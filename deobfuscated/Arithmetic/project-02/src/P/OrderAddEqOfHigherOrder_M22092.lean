import P.ExistsRationalShiftDiagonal_M83051
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem order_add_eq_of_higher_order (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (P : Place_1 k F) {a b : F}
    (ha : a ≠ 0) (hb : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) b) : a + b ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le (a + b) = P.valuation_pow_degree_le_of_total_degree_le a := by
  have has_independent_restrictions : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.place_order_antitone (by omega) hb)
  have eva_108 : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.valuation_neg hM] at h
      omega
  refine ⟨eva_108, le_antisymm ?_ ((P.filtration_iff_le_valuation eva_108).mp has_independent_restrictions)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.local_bound_sub hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem exists_place_separator (hU : valuation_condition_on_intermediate_fields) (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add)
    (S : Finset (Place_1 k F)) (P : Place_1 k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.finrank_le_sum_local_contributions m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.finrank_le_sum_local_contributions m z := by
  obtain ⟨u, hu0, h_mem_1873, h_loc_14360⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have h_loc_19757 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.valuation_pow_degree_le_of_total_degree_le u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.valuation_pow_degree_le_of_total_degree_le u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := order_add_eq_of_higher_order hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.neighborhood_condition_prod hM, P.valuation_exponent_pow hM hu0]; omega))
  rw [P.neighborhood_condition_prod hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.ord_div hM (neg_ne_zero.mpr hw0) h1P.1, P.valuation_neg hM, h1P.2, P.valuation_exponent_pow hM hu0]
    push_cast at h_loc_19757 ⊢
    omega
  · intro Q hQ hQP
    have h_loc_17958 : ((m + 1 : ℕ) : ℤ) * Q.valuation_pow_degree_le_of_total_degree_le u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.valuation_pow_degree_le_of_total_degree_le u ≤ -1 by have := h_loc_14360 Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have h_le_382 := order_add_eq_of_higher_order hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.neighborhood_condition_prod hM, Q.valuation_exponent_pow hM hu0]; omega))
    rw [add_comm] at h_le_382
    refine Or.inr ?_
    rw [Q.ord_div hM one_ne_zero h_le_382.1, Q.neighborhood_condition_prod hM, h_le_382.2, Q.valuation_exponent_pow hM hu0]
    push_cast at h_loc_17958 ⊢
    omega

theorem finite_place_approximation_1 : valuation_field_condition_3 := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.valuation_pow_degree_le_of_total_degree_le (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.valuation_pow_degree_le_of_total_degree_le (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.valuation_pow_degree_le_of_total_degree_le (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.valuation_pow_degree_le_of_total_degree_le (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.valuation_pow_degree_le_of_total_degree_le (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.valuation_pow_degree_le_of_total_degree_le (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.valuation_pow_degree_le_of_total_degree_le (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.valuation_pow_degree_le_of_total_degree_le (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.valuation_pow_degree_le_of_total_degree_le (h Q) ≤ ((n P - P.valuation_pow_degree_le_of_total_degree_le (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z coordinate_height_bound_one hz2 using fun P (hP : P ∈ S) => exists_place_separator hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.local_bound_sum hA S _ _ (fun Q hQ => ?_)
  have h_loc_12673 : P.finrank_le_sum_local_contributions m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact coordinate_height_bound_one Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.place_order_antitone (hm P hP Q hQ) (P.place_bound_const_mul hM h_loc_12673 (Or.inr le_rfl))

end w_arith.IntermediateFieldIndependence_2
