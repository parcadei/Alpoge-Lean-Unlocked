import P.MemNegativeWeightSpaceIff_M54183
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.DehomogenizationCoefficientSpec_M90307

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset
variable {n : ℕ} {L : IntegralLieBracket n} {y u v w : Fin n → ℝ}

theorem adjoint_commutator_eq_adjoint (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (block_mem_lie_algebra_iff u) * ad L ℂ (block_mem_lie_algebra_iff v) - ad L ℂ (block_mem_lie_algebra_iff v) * ad L ℂ (block_mem_lie_algebra_iff u) = ad L ℂ (block_mem_lie_algebra_iff w) := by
  rw [← ad_mul_vec_eq_commutator, ← e, complexify_mul_vec_1, ad_complexification u]
theorem ad_commutator_eq_neg_ad (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (block_mem_lie_algebra_iff u) * ad L ℂ (block_mem_lie_algebra_iff v) - ad L ℂ (block_mem_lie_algebra_iff v) * ad L ℂ (block_mem_lie_algebra_iff u) = -ad L ℂ (block_mem_lie_algebra_iff w) := by
  rw [adjoint_commutator_eq_adjoint e, ← ad_neg_2]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem commute_ad_of_complexification (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (block_mem_lie_algebra_iff u)) (ad L ℂ (block_mem_lie_algebra_iff v)) := sub_eq_zero.1 ((adjoint_commutator_eq_adjoint e).trans ad_zero_2)
theorem trace_ad_sq_mul_ad_eq_zero (h : y ∈ homogeneous_system_of_integral_extension L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (killing_det_ne_zero (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * scaled_mul_mem_filtration L ℂ = -(scaled_mul_mem_filtration L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * ad_skew_adjoint_1 a - (ad L ℂ b)ᵀ * ad_skew_adjoint_1 a * ad L ℂ a +
      ad_skew_adjoint_1 b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (scaled_mul_mem_filtration L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (scaled_mul_mem_filtration L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem conj_transpose_scaled_intertwining {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (scaled_matrix_intertwining Y)ᴴ * K = K * scaled_matrix_intertwining (-X) := by
  simp only [scaled_matrix_intertwining, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem ad_skew_form (u : Fin n → ℝ) : (ad L ℂ (block_mem_lie_algebra_iff u))ᴴ * scaled_mul_mem_filtration L ℂ = -(scaled_mul_mem_filtration L ℂ * ad L ℂ (block_mem_lie_algebra_iff u)) := by
  rw [← transpose_ad_mul_eq_neg_mul_ad, ad_complexification]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem lie_matrix_descent : Lie.matrix_descent_1 := by
  rintro n L y h b - s t c ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, -⟩ B hB
  simp only [Lie.exists_integral_commutator_expansion] at map_ring_bifiltration_exp_mul_exp
  have sec_103 : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => adjoint_condition_iff.1 (mem_positive_subspace_iff.1 (f2 a).2.2.1)
  have exists_alg_equiv_of_fixed_values : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [ad_mul_vec_eq_neg_swap y, mulVec_neg, (map_ring_bifiltration_exp_mul_exp a b d).2, neg_zero]
  have deriv_eq_sub_base_value : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := exists_section_derivative_matrix (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [exists_alg_equiv_of_fixed_values a b d, sec_103, mulVec_neg, (map_ring_bifiltration_exp_mul_exp a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have dot_product_ad_eq : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have integral_matrix_hypotheses_transfer : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [exists_section_derivative_matrix, dot_product_ad_eq, ad_mul_vec_eq_neg_swap _ y, exists_section_derivative_matrix y (c a), ad_mul_vec_self_1, mulVec_neg, sec_103, mulVec_neg, ad_mul_vec_self_1]
    simp [ad_zero_2]
  have tr : ∀ a, (ad L ℂ (block_mem_lie_algebra_iff y) * ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ c a : ℝ) := fun a => by
    have shifted_commutator_sandwich_eq_zero := ad_skew_adjoint (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [ad_mul_vec_eq_neg_swap (c a) y, neg_dotProduct, neg_inj, ad_skew_adjoint, sec_103, mulVec_neg, dotProduct_neg, neg_neg, dot_killing_mul_vec_eq_trace_2 y] at shifted_commutator_sandwich_eq_zero
    rw [shifted_commutator_sandwich_eq_zero]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [ad_complexification, trace, mul_apply]
  have g := (Sym_100.ContinuousMatrices_1.sum_100 hB).isUnit
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := opposite_matrix_subspace_identity (H := corrected_block_apply L (block_mem_lie_algebra_iff y)) (X := fun a => ad L ℂ (block_mem_lie_algebra_iff (c a)) - I • ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (block_mem_lie_algebra_iff (c a)) + I • ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (coordinate_condition_of_mem h)
    ((Sym_100.ContinuousMatrices_1.matrix_polynomial_estimate_3 hB).symm.trans (by rw [algebra_transform_2, corrected_block_square, corrected_block_apply, ad_complexification, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => mem_negative_weight_space_iff.2 (by
      rw [corrected_block_apply]
      linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • adjoint_commutator_eq_adjoint (L := L) (u := y) (v := c a) rfl - (I * I) • ad_commutator_eq_neg_ad (sec_103 a) + I_mul_I • ad L ℂ (block_mem_lie_algebra_iff (c a))))
    (fun a => mem_negative_weight_space_iff.2 (by
      rw [corrected_block_apply]
      linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • adjoint_commutator_eq_adjoint (L := L) (u := y) (v := c a) rfl) - (I * I) • ad_commutator_eq_neg_ad (sec_103 a) + I_mul_I • ad L ℂ (block_mem_lie_algebra_iff (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • adjoint_commutator_eq_adjoint (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [algebra_transform_1, algebra_transform_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • ad_commutator_eq_neg_ad (dot_product_ad_eq a) + (2 * I * I) • adjoint_commutator_eq_adjoint (integral_matrix_hypotheses_transfer a) + (2 * I_mul_I) • ad L ℂ (block_mem_lie_algebra_iff (c a)))
    fun a b d => by
      have bracket_quadratic_form_le := commute_ad_of_complexification (map_ring_bifiltration_exp_mul_exp a b d).1
      have definable_formula_exists_arrays := (commute_ad_of_complexification (exists_alg_equiv_of_fixed_values a b d)).smul_right I
      have eva_104 := (commute_ad_of_complexification (exists_alg_equiv_of_fixed_values b a d.symm)).symm.smul_left I
      have definable_exists_finite_coefficient_data := ((commute_ad_of_complexification (deriv_eq_sub_base_value a b d)).smul_left I).smul_right I
      exact ⟨(bracket_quadratic_form_le.sub_left eva_104).sub_right (definable_formula_exists_arrays.sub_left definable_exists_finite_coefficient_data), (bracket_quadratic_form_le.add_left eva_104).add_right (definable_formula_exists_arrays.add_left definable_exists_finite_coefficient_data),
        (bracket_quadratic_form_le.sub_left eva_104).add_right (definable_formula_exists_arrays.sub_left definable_exists_finite_coefficient_data)⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a, c a ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← shifted_commutator_sandwich_eq_zero, ← tr]
    simp only [algebra_transform_2, corrected_block_apply, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, trace_ad_sq_mul_ad_eq_zero h, smul_eq_mul]
    linear_combination (ad L ℂ (block_mem_lie_algebra_iff y) * ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (block_mem_lie_algebra_iff (f a)) = ad L ℂ (block_mem_lie_algebra_iff (∑ a, t a • f a)) := fun f => by
    simp only [← ad_smul_of_comm_ring, ← ad_sum_1]
    exact congrArg _ (funext fun i => by simp [block_mem_lie_algebra_iff])
  replace mul_106 := mul_106 (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at mul_106
  have e : Lie.analytic_matrix_criterion L (Lie.hermitian_pairing_eq_twice_norm_sq L y b) = scaled_matrix_intertwining (ad L ℂ (block_mem_lie_algebra_iff b) + I • ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ y *ᵥ b))) := by
    rw [← ad_smul_of_comm_ring, ← ad_add_3]; rfl
  simp only [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Real.rpow_natCast]
  push_cast
  rw [e, ← mul_106, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (scaled_matrix_intertwining _)ᴴ,
    conj_transpose_scaled_intertwining (X := ad L ℂ (block_mem_lie_algebra_iff b) - I • ad L ℂ (block_mem_lie_algebra_iff (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, ad_skew_form, ad_skew_form, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end finite_scale_index.L
