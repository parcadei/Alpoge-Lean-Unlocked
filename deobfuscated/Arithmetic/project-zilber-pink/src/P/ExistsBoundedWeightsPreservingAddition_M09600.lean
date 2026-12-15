import P.MatrixBoundsOfEntrywiseApprox_M15930
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsBoundedIndexSpanningFamily_M25899
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix Polynomial finite_scale_index.L
section
variable {n : ℕ} {Lt : IntegralLieBracket n} {F : Type} [Field F] [CharZero F] {h : complex_coordinate_condition n F}
theorem exists_bounded_weights_preserving_additions (n : ℕ) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds n) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, PolynomialMethods.stable_under_bounded_equations.exists_bounded_span_witness n⟩
theorem exists_polynomial_condition_of_det_ne_zero (n : ℕ) : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds n) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (Lt : IntegralLieBracket n) (F : Type) [Field F] [CharZero F] h, (scaled_mul_mem_filtration Lt ℚ).det ≠ 0 → matrix_approximation_polynomial_condition Lt h → ∃ h', matrix_approximation_polynomial_condition Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := exists_bounded_weights_preserving_additions n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, h_le_5781, e⟩ := z.exists_integer_basis_of_coeff_bound
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (matrix_local_condition_inv h_le_5781).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have spe_100 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => matrix_ext_of_unit_columns h_le_5781 fun a' => by
    have := (eigenvector_iff_support_weight h_le_5781 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((eigenvector_iff_support_weight h_le_5781 (mul_eq_mul_diagonal_of_eigenvectors e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.exists_section_derivative_matrix, e, e, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := growth_subalgebra.coordinate_relation_set.paired_bounds_of_parity_reduction (L := Lt) (trace_form_det_ne_zero_of_rat u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 h_le_5781 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, spe_100, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', matrix_ext_of_unit_columns h_le_5781 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, aeval_x_sub_int_mul_vec, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (matrix_local_condition_inv h_le_5781).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (eigenvector_iff_support_weight h_le_5781 e1 i x).1 a d m ▸ b d
  · have t1 := eigenvector_iff_support_weight h_le_5781 (mul_eq_mul_diagonal_of_eigenvectors e) 0 x
    have t2 := eigenvector_iff_support_weight h_le_5781 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : IntegralLieBracket n} {h : complex_coordinate_condition n ℚ_[l]}
variable {e : Fin n → ℤ} {v : complex_coordinate_condition n ℚ_[l]} {κ κ' : transform_compatible n ℚ_[l]}
end
end finite_scale_index.RankedValueSpace
