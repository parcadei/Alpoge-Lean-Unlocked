import P.ValuationIntCastLeOne_M82089
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open Polynomial
section h_arg_6615
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : IntegralLieBracket n)
variable [CharZero K]
end h_arg_6615
theorem number_field_extension_of_scale [PolynomialMethods.T.Sc] : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨evr_100, hinv⟩ := valuation_lower_bound_of_relation v L ok
  have exi_122 : (0 : ℝ) ≤ b := by linarith
  have hA : SeparatingLevelCoordinates v b (ad L K h) := separating_coordinates_ad v L exi_122 hb
  refine ⟨aeval (ad L K h) (integer_set_polynomial (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [integer_set_polynomial, map_sum]
    refine Finset.sum_induction _ (SeparatingLevelCoordinates v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg exi_122])
      fun i hi => ?_
    have h_loc_22587 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_loc_22587, Int.card_Icc]; omega
    have := separating_bound_aeval_prod v (mul_nonneg exi_122 exi_122) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_le_1637 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_loc_4385 := Finset.mem_Icc.1 h_loc_22587
      exact separating_bound_lagrange_factor v evr_100 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [rat_aeval_mul_vec_of_eigenvector_1 hy', aeval_indicator_polynomial _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := eq_zero_of_weight_outside_interval L hz (by simpa using hI) hy
      subst this; simp
end finite_scale_index.finitary_prime_condition
