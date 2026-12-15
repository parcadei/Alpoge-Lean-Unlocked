module
public import P.UniformGrowthOfHeightAndSpecialization_M66073
public import P.UniformGrowthOfIndependenceBound_M22364
public import P.FiniteFieldFamilyHypothesisHolds_M32891
public import P.FiniteFieldFamilyConclusionHolds_M23531

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1
open w_arith.Roth_1.Subspace_1

theorem one_le_prod_prime_factors (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem primitive_tuple_bound {A : ℕ → ℕ → ℕ → ℕ} (hA : uniform_independence_bound A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (h_loc_21909 : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := uniform_growth_of_independence_bound hA finite_field_family_hypothesis_holds finite_field_family_conclusion_holds
    n 0 hn x hsum hg h_loc_21909 i
  have hR : ((AbcStatement_1.naturalRadical_1 (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem mul_pow_le_mul_fourth_pow {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem number_field_valuation_of_dimension_bound : uniform_growth_of_height_and_specialization := by
  intro A hA r x hr hsum h_loc_21909 hg i
  have hρ := one_le_prod_prime_factors (∏ j, x j).natAbs
  have finite_group_eq : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have matrix_geometry_identity : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (primitive_tuple_bound hA 2 le_rfl x hsum h_loc_21909 hg i).trans
      (mul_pow_le_mul_fourth_pow finite_group_eq (Real.exp_pos _).le hρ (by decide))
  · exact (primitive_tuple_bound hA 3 (by norm_num) x hsum h_loc_21909 hg i).trans
      (mul_pow_le_mul_fourth_pow matrix_geometry_identity (Real.exp_pos _).le hρ (by decide))

end w_arith.Deduction_1.RationalValues_1
