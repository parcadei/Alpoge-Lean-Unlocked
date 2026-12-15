module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private lemma natural_radical_pos_1 (m : ℕ) : 0 < naturalRadical_1 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_mul_le_1 (m n : ℕ) : naturalRadical_1 (m * n) ≤ naturalRadical_1 m * naturalRadical_1 n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [naturalRadical_1] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos_1 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [naturalRadical_1] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos_1 m).ne'
  classical
  rw [naturalRadical_1, Nat.primeFactors_mul hm hn, naturalRadical_1, naturalRadical_1, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma radical_le_self (m : ℕ) (hm : 0 < m) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma radical_mono_of_dvd (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : naturalRadical_1 m ≤ naturalRadical_1 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem prime_polynomial_condition_holds_4 : prime_polynomial_condition_2 :=
  ⟨radical_mul_le_1, fun m _ hk => by rw [naturalRadical_1, Nat.primeFactors_pow m hk.ne', naturalRadical_1], radical_le_self,
    radical_mono_of_dvd⟩

end Corollaries_1
