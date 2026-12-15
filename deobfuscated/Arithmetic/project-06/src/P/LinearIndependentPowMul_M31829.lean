module
public import P.ExistsPolynomialOfIndependentRatios_M53709

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable (A : V.CartierDivisor)

theorem linear_independent_pow_mul {m N : ℕ} (hm : 0 < m) (f : Fin N → V.K) (hf : LinearIndependent k f)
    (hs : ∀ a, A.Wei_100 m (f a)) {y : V.K} (hy : Transcendental (field_generated_by_family A) y) :
    LinearIndependent k fun p : Fin (m + 1) × Fin N => y ^ (p.1 : ℕ) * f p.2 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact linearIndependent_empty_type
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set s : Fin (m + 1) → V.K := fun j => ∑ a, c (j, a) • f a with h_arg_4937
  have h_loc_2874 : ∀ j, s j ∈ exists_polynomial_of_independent_ratios A m := fun j =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hs a)
  have hsum : ∑ j : Fin (m + 1), y ^ (j : ℕ) * s j = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    simp only [h_arg_4937, Finset.mul_sum, mul_smul_comm]
  have hs0 : ∀ j, s j = 0 := by
    by_contra h
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := not_forall.mp h
    have pair_eq_code_of_equality : f ⟨0, hN⟩ ≠ 0 := hf.ne_zero _
    let r : Fin (m + 1) → field_generated_by_family A := fun j =>
      ⟨s j / f ⟨0, hN⟩, frame_polynomial_ratio_mem A hm (h_loc_2874 j) (hs _) pair_eq_code_of_equality⟩
    apply hy
    refine ⟨∑ j : Fin (m + 1), Polynomial.C (r j) * Polynomial.X ^ (j : ℕ), ?_, ?_⟩
    · intro hp
      have hc0 := congrArg (fun q => Polynomial.coeff q (eventually_eq_of_equal_invariants : ℕ)) hp
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] at hc0
      have hc1 := congrArg (fun x : field_generated_by_family A => (x : V.K)) hc0
      simp only [r, IntermediateField.coe_zero, div_eq_zero_iff, pair_eq_code_of_equality, or_false] at hc1
      exact hj0 hc1
    · simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, r]
      have height_ratio_le : ∑ j : Fin (m + 1), s j / f ⟨0, hN⟩ * y ^ (j : ℕ) =
          (∑ j : Fin (m + 1), y ^ (j : ℕ) * s j) / f ⟨0, hN⟩ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [height_ratio_le, hsum, zero_div]
  intro p
  exact Fintype.linearIndependent_iff.mp hf (fun a => c (p.1, a)) (hs0 p.1) p.2

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
