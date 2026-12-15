module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem weighted_homogeneous_const_mul {w : Fin 2 → ℕ} {φ : local_pair_relation p} {δ : ℕ} (c : preserves_product_and_polynomial p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem prime_first_variable : Prime (X 0 : local_pair_relation p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (preserves_product_and_polynomial p))
  rw [← finSuccEquiv_X_zero (R := preserves_product_and_polynomial p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (preserves_product_and_polynomial p) 1).toMulEquiv).mp h

theorem prime_nat_bound_of_polynomial (h_arg_1643 : auxiliary_degree_condition_2) : polynomial_elimination_condition_38 := by
  intro p _ a b x ha hb _ h_lt_1110 hx
  haveI : DecompositionMonoid (local_pair_relation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (local_pair_relation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (local_pair_relation p); exact inferInstance)
  have h_le_7069 : (b : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_loc_17272 : ((x 0 : ℤ) : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_loc_21006 : ((x 1 : ℤ) : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (preserves_product_and_polynomial p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_loc_11872 : local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) =
      C (((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : preserves_product_and_polynomial p) ^ b) * X 1 ^ a := by
    simp [local_pair_of_polynomial, mem_span_bounded_kernel_vectors]
  have hpd : pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) = C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_loc_11872, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a ≠ 0 := mul_ne_zero h_le_7069 (pow_ne_zero _ h_loc_21006)
  have hX : ¬ (X 0 : local_pair_relation p) ∣ local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → preserves_product_and_polynomial p)) he
    rw [h_loc_11872] at h
    simp [zero_pow hb.ne', h_loc_17272] at h
  have h_prime_16 : IsRelPrime (X 0 : local_pair_relation p) (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) := by
    intro d h_mem_828 h_diff_78
    obtain ⟨e, he⟩ := h_mem_828
    rcases prime_first_variable.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ h_diff_78) hX
  have h_prime_7 : IsRelPrime (C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) : local_pair_relation p) (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : preserves_product_and_polynomial p) * ((x 1 : ℤ) : preserves_product_and_polynomial p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p (mem_span_bounded_kernel_vectors a b x),
    -(C (b : preserves_product_and_polynomial p) * X 1 ^ p * pderiv 0 (local_pair_of_polynomial p (mem_span_bounded_kernel_vectors a b x))), p • ((b - 1) • w_arith.Roth_1.wt a b 0), ?_,
    (weighted_homogeneous_const_mul _ ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 0).pow (b - 1))).pow p,
    (h_prime_7.mul_left h_prime_16.pow_left).pow_left, ?_⟩
  · rw [auxiliary_coeff_poly, hpd]
  · rw [(h_arg_1643 p a b 0 (mem_span_bounded_kernel_vectors a b x)).1, ← map_neg]
    congr 1
    ring

end w_arith.Roth_1.NaturalScalarFamilyCondition
