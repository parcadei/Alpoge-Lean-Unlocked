import P.ValuationNatCastLeOne_M78181
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section h_arg_13390
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : IntegralLieBracket n)
variable [CharZero K]
end h_arg_13390
section h_arg_450
variable {n : ℕ} (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K]
variable {L K}
end h_arg_450
section h_arg_1041
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]
end h_arg_1041
theorem intermediate_field_of_scale [PolynomialMethods.T.Sc] : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨evr_100, hf⟩ := factorial_valuation_lower_bound v L ok
  have exi_122 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_group hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have eventually_det_norm_controls_sum : ad L K (k.1 *ᵥ y) = conjugation_ring_hom k (ad L K y) := hk.adjoint_matrix_eq k.mul_inv y
    refine ⟨by rw [eventually_det_norm_controls_sum]; exact hn.map (conjugation_ring_hom k), ?_⟩
    rw [eventually_det_norm_controls_sum, ← IsNilpotent.map_exp hn (conjugation_ring_hom k), ← hg]
    rfl
  · intro y hy
    refine ⟨exp_ad_unit hy, ⟨hy, rfl⟩, ⟨by rw [finite_scale_index.L.ad_neg_2]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [finite_scale_index.L.ad_neg_2]
    intro r tendsto_inv_pow_at_top_zero norm_leading_coeff_mul_le hr
    have hA := ad_separating_coordinates v L tendsto_inv_pow_at_top_zero hr
    show SeparatingLevelCoordinates v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (SeparatingLevelCoordinates v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg exi_122 c) tendsto_inv_pow_at_top_zero) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine coordinate_bound_mono (coordinate_bound_smul hq exi_122 (coordinate_bound_pow tendsto_inv_pow_at_top_zero hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tendsto_inv_pow_at_top_zero norm_leading_coeff_mul_le i) exi_122) tendsto_inv_pow_at_top_zero
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ evr_100 hi') tendsto_inv_pow_at_top_zero
end finite_scale_index.finitary_prime_condition
