module
public import P.PowerfulPartMulRadicalSqBound_M81656

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1

namespace finite_selection_condition_1

theorem natural_radical_pos_1 (m : ℕ) : 0 < naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem radical_mul_le_1 (a b : ℕ) : naturalRadical_1 (a * b) ≤ naturalRadical_1 a * naturalRadical_1 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (naturalRadical_1 0) (natural_radical_pos_1 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (naturalRadical_1 0) (natural_radical_pos_1 a)
  unfold naturalRadical_1
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end finite_selection_condition_1

theorem radical_prod_le : finite_selection_condition_1 := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [naturalRadical_1]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (finite_selection_condition_1.radical_mul_le_1 _ _).trans (Nat.mul_le_mul_left _ ih)

end w_arith.FiniteIndexFilters
