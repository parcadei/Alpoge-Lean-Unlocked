import P.ExistsIntegerMulOfDenDvd_M15143
import P.UniformGrowthOfIndependenceBound_M22364
import P.FiniteFieldFamilyConclusionHolds_M23531
import P.FiniteFieldFamilyHypothesisHolds_M32891
import P.FilteredModelLiftZero_M15024

namespace w_arith.Deduction_1.RationalValues_1
open w_arith.Roth_1.Subspace_1 w_arith.E.finite_set_log_bound

def InjectiveFrom_1 (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem fueter_polya_bound_of_small_indices {A : ℕ → ℕ → ℕ → ℕ} (hA : uniform_independence_bound A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : fueter_polya_assertion B := by
  intro r x hr hsum h_loc_21909 hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := uniform_growth_of_independence_bound hA finite_field_family_hypothesis_holds finite_field_family_conclusion_holds
    n 0 two x hsum hg h_loc_21909 i
  have hR : ((AbcStatement_1.naturalRadical_1 (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem double_exp_gap {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem derivation_polynomial_relation (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = AbcStatement_1.tower_1 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, AbcStatement_1.tower_1]

theorem injective_from_of_large (z : ℕ) (hz : 421 ≤ z) : InjectiveFrom_1 z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine fueter_polya_conjecture_holds_1 (2 ^ 2 ^ AbcStatement_1.tower_1 4 (y + 400)) (fueter_polya_bound_of_small_indices (uniform_independence_bound_of_fueter_polya linear_independence_bound_spec_for_kappa
    packing_polynomial_condition_holds fueter_polya_conjecture_holds fueter_polya_condition_holds_1 fueter_polya_conjecture_holds_3)
      fun m hm => ExplicitConstantsForm_1.filtered_lift_zero_parameter (by omega) (by omega) (by omega)) n odd ?_
  rw [derivation_polynomial_relation, AbcStatement_1.tower_1, AbcStatement_1.tower_1] at le
  exact (double_exp_gap (le_trans (by omega) (self_le_tower 4 (y + 400))) (add_tower_le_tower_add 4 (y + 400) 1)).trans_le le

theorem Statement_4 : InjectiveFrom_1 421 := injective_from_of_large 421 le_rfl

end w_arith.Deduction_1.RationalValues_1
