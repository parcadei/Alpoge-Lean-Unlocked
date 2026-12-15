import P.LocalBoundMatrixImage_M96196

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds)
open N.A (ApproximateQuadraticForm approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix)
open scoped N.monodromy_comparison_condition
theorem exists_maximal_ideal_of_valuation (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) : valuation_derivation_principle fun c D X => ∀ (B : ℕ) (α : Fin 2 → transform_compatible D.n ℚ) x, 0 < B → (∀ i, D.OrderedFamilyIso D (α i) ∧ rational_matrix_bound_2 B (α i) ∧
    aeval_eq_zero_iff_of_prime_relation (α i) x = x) → WronskianValuationBounds D B x → ∃ v a : Fin D.n → complex_coordinate_condition D.n ℤ, (∀ j, (∀ i, bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ projective_line_zero_count (v j) = projective_line_zero_count (v j) ∧
      bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ projective_line_zero_count (a j) = projective_line_zero_count (a j)) ∧ quadratic_forms_eq_sum_embeddings D x (projective_line_zero_count (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ projective_line_zero_count (a j) = 0) ∧ ((∀ j, ad D.L ℝ (projective_line_zero_count (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => projective_line_zero_count (a j))) := fun n => by
  obtain ⟨c, w⟩ := exists_matrix_action_bound w n
  obtain ⟨c1, map_zeta_ratio_inv_action⟩ := local_bound_matrix_image z n 4
  obtain ⟨c2, determinant_product_equations_of_fintype⟩ := local_bound_matrix_image z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x constantZero_1 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have evr_100 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero_1
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := matrix_reduction_of_auxiliary_bounds S.1
  choose q q0 bracket_quadratic_form_le exi_145 using fun i => (h i).2.1
  let A : Fin 2 → complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ := fun i => (q i : ℝ) • ((bifiltration_and_deriv_compatibility_of_over (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (exists_common_pullback_ring P j) ∈ to_laurent_series D.n ∧ ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) (A i (exists_common_pullback_ring P j)) (A i (exists_common_pullback_ring P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ exists_common_pullback_ring P j - exists_common_pullback_ring P j) ∈ _ ∧ ApproximateQuadraticForm (valuation_specialization_of_integral_generator D) (coordinate_field_condition_matrix D x) ((q i : ℝ) • (bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ exists_common_pullback_ring P j - exists_common_pullback_ring P j)) ((q i : ℝ) • _) ≤ _
    have := quadratic_form_map_mul_vec (finite_family_of_ordered_iso_1 (h i).1).1 x (exists_common_pullback_ring P j) (exists_common_pullback_ring P j)
    have a := zero_free_polydisc_add t (S.tendsto_of_flat_valuation_transfer j) (S.tendsto_of_flat_valuation_transfer j)
    rw [show bifiltration_and_deriv_compatibility_of_over (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (exists_common_pullback_ring P j) ▸ sub_mem (smul_mul_vec_mem_laurent_space (exi_145 i) (coordinate_mem_field_1 j)) (smul_mem_laurent_space ⟨q i, rfl⟩ (coordinate_mem_field_1 j)), (approximate_quadratic_form_smul_diag _ _).trans_le
      ((zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (q i).cast_nonneg ((Nat.cast_le.2 (bracket_quadratic_form_le i)).trans tb)) ((C.quadratic_sub_le _ _).trans
        (by linarith [zero_free_polydisc_add t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := map_zeta_ratio_inv_action D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := determinant_product_equations_of_fintype D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (pow_le_restrict_scalars t (by omega))⟩, fun j i => ⟨laurent_bracket_mem (v1 j).1 (coordinate_mem_field_1 i),
      (C.power_series_lift_of_generators _ _).trans ((zero_free_polydisc_mul t (v1 j).2.1 (S.tendsto_of_flat_valuation_transfer i) (C.dot_mul_vec_nonneg_of_mem _)).trans (pow_le_restrict_scalars t (by omega)))⟩⟩)
  choose v' wed_100 using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => projective_line_zero_count (v' j)) = v := funext wed_100
  obtain rfl : (fun j => projective_line_zero_count (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (quadratic_form_eq_neg_dot_product _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (projective_line_zero_count (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end finite_scale_index.polynomial_differentiation_condition_1.U
