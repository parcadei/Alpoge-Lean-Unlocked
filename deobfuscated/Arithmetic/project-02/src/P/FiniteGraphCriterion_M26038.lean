import P.CMFieldProperties_M94889
import P.RemainingEdgesSublist_M56982
import P.RemainingEdgesSublist_M06300

open Function

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

private lemma branch_pow_of_fixed (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.DirectionalValuationData (d + 2)) (h1 : exists_real_invertible_intertwiner ε v x = 1) (wed_100 : paired_branch_step ε v x = v) :
    ∀ n : ℕ, exists_real_invertible_intertwiner ε v (x ^ n) = 1 ∧ paired_branch_step ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := branch_pow_of_fixed hW ε v x h1 wed_100 n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, wed_100, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma vertex_invariant_zpow (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.DirectionalValuationData (d + 2)) (h1 : exists_real_invertible_intertwiner ε v x = 1) (wed_100 : paired_branch_step ε v x = v)
    (n : ℤ) : exists_real_invertible_intertwiner ε v (x ^ n) = 1 ∧ paired_branch_step ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, wed_100] at hm
  have hd : paired_branch_step ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : exists_real_invertible_intertwiner ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using branch_pow_of_fixed hW ε v x h1 wed_100 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact branch_pow_of_fixed hW ε v x⁻¹ hi hd (n + 1)

private lemma paired_branch_pow_eq_iterate (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ n) = (fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, paired_branch_pow_eq_iterate hW ε S v n, iterate_succ_apply']

private lemma sum_range_period_mul {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, sum_range_period_mul ha k]
    simp only [hper]
    push_cast
    ring

private lemma closed_edge_set_property (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hBC : finite_norm_condition_3)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (wed_100 : Closed_1 ε S v) :
    0 < minimalPeriod (fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)) v ∧
      exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ minimalPeriod (fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)) v) = 1 := by
  classical
  set f := fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ n) = 1 := wed_100
  set N := Nat.find hex
  obtain ⟨lie_103, hN1⟩ : 0 < N ∧ exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ N) = 1 := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ j, 0 < j → j < N → exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ j) ≠ 1 :=
    fun j hj h_le_4657 h => Nat.find_min hex h_le_4657 ⟨hj, h⟩
  have hsum := w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderedBasis.integral_polynomial_graph_bound hN hB hW hBC ε S v N lie_103 hN1 stable_subspace_of_commuting_span
  have hper := w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderBasis.sum_orbit_lengths_eq hN hB hW hBC ε hε S v wed_100
  have h_loc_10128 : f^[N] v = v := by
    rw [← paired_branch_pow_eq_iterate hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have h_loc_6042 : p ∣ N := IsPeriodicPt.minimalPeriod_dvd h_loc_10128
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, lie_103, h_loc_10128⟩
  obtain ⟨k, hk⟩ := h_loc_6042
  have h_loc_17970 : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (f^[j] v) (card_le_of_derivative_lower_bound S))).length : ℤ) with ha
  have h_loc_14877 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, h_loc_17970.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, paired_branch_pow_eq_iterate hW ε S v j]
    rfl
  rw [hk, sum_range_period_mul h_loc_14877 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have val_151 : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast val_151]
  rw [← this]
  exact ⟨lie_103, hN1⟩

theorem finite_graph_criterion : ideal_bound_condition_3 := by
  intro hw d V _ _ ε S v hε wed_100 g hg h_loc_13220
  have hW := hw.compatibility_condition_15
  have hL := fun z => hW d V ε z
  set f := fun w => paired_branch_step ε w (card_le_of_derivative_lower_bound S)
  set p := minimalPeriod f v
  have hoff : ¬uniform_polynomial_criterion ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 wed_100
  simp only [uniform_polynomial_criterion, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, h_loc_13220]
  obtain ⟨hp0, hP⟩ := closed_edge_set_property hw.normalForm hw.branch hW hw.filtered_finite_place_log_norm_sum ε hε S v wed_100
  have h_loc_13041 : paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ p) = v := by
    rw [paired_branch_pow_eq_iterate hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨tangent_size_one_of_height_axioms, h_loc_3709⟩ := vertex_invariant_zpow hW ε v _ hP h_loc_13041 (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : card_le_of_derivative_lower_bound S ^ n = (card_le_of_derivative_lower_bound S ^ p) ^ (n / p) * card_le_of_derivative_lower_bound S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (card_le_of_derivative_lower_bound S) p, ← zpow_mul, ← zpow_natCast (card_le_of_derivative_lower_bound S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((card_le_of_derivative_lower_bound S ^ p) ^ (n / p))).1 (card_le_of_derivative_lower_bound S ^ r)
  rw [← hsplit, h_loc_3709, tangent_size_one_of_height_axioms, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← paired_branch_pow_eq_iterate hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
