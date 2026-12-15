module
public import P.ProjectorFinitePrimeCondition_M36024
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
open Module

public theorem matrix_norm_cutoff : projector_finite_prime_condition := by
  intro F E K _ _ _ _ f O δ hfin exists_weighted_homogeneous_monic_relation y hy
  classical
  have h_linIndep_45 : ¬ LinearIndependent F (fun i : Fin (δ + 1) => y ^ (i : ℕ)) := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at h_linIndep_45
  obtain ⟨c, hc, i0, mul_vec_mem_kernel⟩ := h_linIndep_45
  set a : Fin (δ + 1) → K := fun i => f (algebraMap F E (c i)) * f y ^ (i : ℕ) with ha
  have hsum : ∑ i, a i = 0 := by
    have := congrArg f hc
    simp only [map_sum, map_zero, Algebra.smul_def, map_mul, map_pow] at this
    exact this
  have hy0 : O.valuation (f y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 hy)
  have com_102 : ∀ i, O.valuation (a i) = O.valuation (f (algebraMap F E (c i))) * O.valuation (f y) ^ (i : ℕ) :=
    fun i => by rw [ha, map_mul, map_pow]
  have key : ∀ p q : Fin (δ + 1), (p : ℕ) < q → O.valuation (a p) = O.valuation (a q) →
      O.valuation (a q) ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ c : F, c ≠ 0 ∧
        O.valuation (f y) ^ k = O.valuation (f (algebraMap F E c)) := by
    intro p q hpq wed_100 tan_101
    have h_loc_4405 : c q ≠ 0 := fun h => tan_101 (by rw [com_102, h]; simp)
    have hcp : c p ≠ 0 := fun h => tan_101 (by rw [← wed_100, com_102, h]; simp)
    have h_ne_zero_866 : O.valuation (f (algebraMap F E (c q))) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 h_loc_4405))
    refine ⟨q - p, by omega, by have := q.2; omega, c p / c q, div_ne_zero hcp h_loc_4405, ?_⟩
    rw [com_102, com_102] at wed_100
    rw [map_div₀, map_div₀, map_div₀, eq_div_iff h_ne_zero_866]
    apply mul_right_cancel₀ (pow_ne_zero (p : ℕ) hy0)
    rw [wed_100, mul_comm (O.valuation (f y) ^ (q - p : ℕ)), mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (a i))
    ⟨i0, Finset.mem_univ _⟩
  have hj0 : O.valuation (a j) ≠ 0 := by
    have h1 := hj i0 (Finset.mem_univ _)
    have h2 : O.valuation (a i0) ≠ 0 := by
      rw [com_102]
      exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero f).2 ((_root_.map_ne_zero _).2 mul_vec_mem_kernel)))
        (pow_ne_zero _ hy0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hex : ∃ i, i ≠ j ∧ O.valuation (a i) = O.valuation (a j) := by
    by_contra eva_108
    push_neg at eva_108
    have := Valuation.map_sum_eq_of_lt O.valuation (Finset.mem_univ j) fun i hi =>
      lt_of_le_of_ne (hj i (Finset.mem_univ _)) (eva_108 i (by simpa using hi))
    rw [hsum, map_zero] at this
    exact hj0 this.symm
  obtain ⟨i, hij, wed_100⟩ := hex
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact key i j h wed_100 hj0
  · exact key j i h wed_100.symm (wed_100 ▸ hj0)

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
