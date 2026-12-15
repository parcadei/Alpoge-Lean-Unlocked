import P.UniformBoundSelfAdjointIntegralMatrix_M10432
import P.ExistsPositiveTraceRatio_M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.R
open Matrix SiegelGeometry
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem exists_local_subgroup_bound (red : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (n : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.Moc_103 fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), DifferentialHeightData c ((real_matrix_of_int P.1)ᵀ * Q * real_matrix_of_int P.1) χ := by
  refine (red n).projective_point_condition_mono fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have matrix_tuple_value := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ exi_130 n :=
    ⟨((show (t • Q).IsSymm from matrix_tuple_value.1).map _).smul _, im.symm ▸ matrix_tuple_value⟩
  obtain ⟨γ, ⟨auxiliary_polynomial_substitution_1, self_adjoint_lie_projection_reindex⟩, r1, r2, add_le_mul_add_div, -⟩ := H _ hτ
  have x := (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((SiegelGeometry.arithmeticAction_1 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := self_adjoint_lie_projection_reindex.1
  generalize SiegelGeometry.arithmeticAction_1 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over (fromBlocks A B C D) = fromBlocks (real_matrix_of_int A) (real_matrix_of_int B) (real_matrix_of_int C) (real_matrix_of_int D) from fromBlocks_map _ _ _ _ _,
    complex_of_rooted_direction_system, complex_of_rooted_direction_system, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at add_le_mul_add_div
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_loc_7414 := self_adjoint_lie_projection_reindex.det_pos.ne'.isUnit
  have s1 : real_matrix_of_int B * (real_matrix_of_int C)ᵀ + -(real_matrix_of_int A * (real_matrix_of_int D)ᵀ) = -1 := by
    have := congrArg number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : real_matrix_of_int D * (real_matrix_of_int C)ᵀ + -(real_matrix_of_int C * (real_matrix_of_int D)ᵀ) = 0 := by
    have := congrArg number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : real_matrix_of_int D * (t • Q)⁻¹ * (real_matrix_of_int D)ᵀ + real_matrix_of_int C * (t • Q) * (real_matrix_of_int C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (real_matrix_of_int D)ᵀ - x.2.2.2 * (real_matrix_of_int C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ real_matrix_of_int C i j ^ 2 := by
      simpa [real_matrix_of_int] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => real_matrix_of_int C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (real_matrix_of_int C i))
    have a3 : 0 ≤ (real_matrix_of_int D * (t • Q)⁻¹ * (real_matrix_of_int D)ᵀ) i i := (matrix_tuple_value.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have le_one_sub_inv_mul : (real_matrix_of_int C * (t • Q) * (real_matrix_of_int C)ᵀ) i i = t * (real_matrix_of_int C i ⬝ᵥ Q *ᵥ real_matrix_of_int C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have iterate_two_pow_le_ack := congrFun (congrFun S i) i
    have iterate_ack_le_higher_ack := add_le_mul_add_div (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_loc_7414, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at iterate_ack_le_higher_ack
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans iterate_ack_le_higher_ack
    rw [Matrix.add_apply, le_one_sub_inv_mul] at iterate_two_pow_le_ack
    have iterate_ack_six_le_ack_eight : t * l ≤ Y⁻¹ i i := by nlinarith
    have hierarchy_le_of_domain_vector := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left iterate_ack_six_le_ack_eight (mul_nonneg (sq_nonneg c) (this.le.trans iterate_ack_six_le_ack_eight))]
  have z : real_matrix_of_int (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have ist_101 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have ite_101 : real_matrix_of_int D * (real_matrix_of_int A)ᵀ = 1 := (real_matrix_of_int_mul D Aᵀ).symm.trans (ist_101 ▸ map_one number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over)
  have y : real_matrix_of_int A * Q * (real_matrix_of_int A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (real_matrix_of_int A) h_loc_7414]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ matrix_tuple_value.det_pos.ne'.isUnit, mul_assoc, ite_101, mul_one]
  have inu_100 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 ist_101, ist_101⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos inu_100 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos inu_100, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) inu_100.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (add_le_mul_add_div m) inu_100.le
end finite_scale_index.R
