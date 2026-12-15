import P.ArithmeticFunctionFamilyMono_M29294
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (complex_coordinate_condition n K)) (H : complex_coordinate_condition n K)
variable {c V H}
end
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [PolynomialMethods.T.Sc] {S : PolynomialMethods.T.BoundedCoefficientFamily} {i : ℕ} (c g k : ℕ) [PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    PolynomialMethods.T.has_normalized_inverse_data S (PolynomialMethods.T.WeightedIrreducibilityBounds (prime_weight_threshold c g k)) i := normalized_inverse_of_weight_bounds (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [prime_weight_threshold, Function.iterate_succ_apply', ← prime_weight_threshold, affine_iteration_step, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem intermediate_field_descent_of_extension [PolynomialMethods.T.Sc] (hG : finite_scale_index.finitary_prime_condition.T.exists_adjoint_weight_projector) (hE : finite_scale_index.finitary_prime_condition.T.polynomial_methods_intermediate_field_condition) : finite_scale_index.finitary_prime_condition.T.polynomial_scale_condition_1 := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  refine ⟨max (1 + prime_weight_condition_4 + prime_weight_threshold c prime_weight_condition_4 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_loc_2816 V h r hz hh hV h_loc_5717 h0 hr
  have hb := one_le_relation_bound L v h_loc_2816
  have hz' := integral_matrix_realization_neg_1 L hz
  have analytic_polynomial_condition_94 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [finite_scale_index.L.ad_neg_2, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_loc_5717 x hx)
  have h_loc_11927 := h_le_7729 n L K v b h_loc_2816 (-h) hz' (arithmetic_family_neg_1 v hh)
  obtain ⟨h_loc_17460, -, -⟩ := hCE n L K v b h_loc_2816
  refine ⟨fun m hm h_loc_16964 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763⟩ := stable_subspace_filtration_estimate L v h_loc_2816 hV hz' analytic_polynomial_condition_94 h_loc_11927 h0 hr hm h_loc_16964
    exact ⟨s.prod, ⟨s, hs1.le, rfl, radius_condition_mono L v det_eq_weight_two_minor
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_le_7763⟩
  obtain ⟨s, hs1, rfl, det_eq_weight_two_minor⟩ := hu
  have h_loc_2198 : matrix_list_bound L v V (-h) r s := det_eq_weight_two_minor
  have hinv : matrix_list_bound L v V (-h) r (s.map (·⁻¹)).reverse := admissible_list_reverse_inv L v h_loc_2198
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨list_prod_mem_arithmetic_subgroup L v h_loc_2198, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => product_sub_self_mem_lower_filtration L v hz' h_loc_2198 hy, ?_⟩
  · refine separating_level_coordinates_mono v (product_sub_one_coordinate_bound L v hz' h_loc_2816 h0 hr h_loc_2198) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => list_prod_mul_vec_mem L v hV hz' h_loc_2198 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact list_prod_mul_vec_mem L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : matrix_list_bound L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ arithmetic_matrix_subgroup L K :=
        (arithmetic_matrix_subgroup L K).mul_mem ((arithmetic_matrix_subgroup L K).inv_mem (list_prod_mem_arithmetic_subgroup L v h_loc_2198)) (list_prod_mem_arithmetic_subgroup L v hs'')
      have hm : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_loc_17460 hmem).1).1
      refine eq_one_of_fixes_grading_and_lowers L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := product_sub_self_mem_lower_filtration L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact product_sub_self_mem_lower_filtration L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact product_sub_self_mem_lower_filtration L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lower_bound_mono L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end finite_scale_index.finitary_prime_condition
