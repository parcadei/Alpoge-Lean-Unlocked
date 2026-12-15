import P.TrdegOfIndependentCoordinatePolynomial_M99235
import P.ExistsPositiveTraceRatio_M89270
import P.DeterminantProductEquationsOfFintype_M59801
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties SiegelGeometry.finite_place_chordal_distance_properties.T IntermediateField
open W (BoundedAlgebraicInteger bounded_complex_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : WittCoordinateLift g} {V : Fin m → upper_half_plane_relation g ℤ}
theorem exists_uniform_period_matrix_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g).eve_100 (PolynomialMethods.FiniteVariableFamily.Moc_103 c)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (C : ℕ) => ∀ (τ : WittCoordinateLift g) (A : upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ → exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → eval_ratio_field_descent A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model (PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.mul_vec_mem_ideal (le_refl (g + g)))
  obtain ⟨c', hc', determinant_product_equations_of_pos⟩ := PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.determinant_product_equations_of_pos g c hc
  obtain ⟨C, det_102⟩ := PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.det_102 (power_series_order_ideal g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ r.1
  replace derivation_coordinate_eq_sum : _ = _ := derivation_coordinate_eq_sum
  have ad_intertwine_mul_vec : real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have sec_103 := J_squared (Fin g) ℝ
  have ad : ∀ A : upper_half_plane_relation g ℤ, real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (real_matrix_of_int A)ᵀ * J _ ℝ) := fun A => by
    rw [← ad_intertwine_mul_vec, show (real_matrix_of_int A)ᵀ = real_matrix_of_int Aᵀ from rfl, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3]
    exact Matrix.map_neg _ (by simp) _
  have shifted_commutator_sandwich_eq_zero : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → exists_derivation_over_algebraic_extension (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ exists_matrix_of_integral_pairing τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [to_real_of_int, transpose_mul, transpose_mul] at this
    change _ = _
    rw [to_real_of_int, ad]
    have h_loc_22924 : J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ + complex_of_rooted_direction_system τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ * sec_103 + sec_103 * complex_of_rooted_direction_system τ * J (Fin g) ℝ -
        J (Fin g) ℝ * derivation_coordinate_eq_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (real_matrix_of_int A)ᵀ * derivation_coordinate_eq_sum - h_loc_22924 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have mul_106 : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → (finite_type_of_open_fiber_point τ)⁻¹ * (real_matrix_of_int A)ᵀ * finite_type_of_open_fiber_point τ = real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := shifted_commutator_sandwich_eq_zero A h
    rw [to_real_of_int] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (real_matrix_of_int (-_)) deriv_eq_sub_base_value.det_pos.ne'.isUnit, finite_type_of_open_fiber_point, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -sec_103 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ
  refine (det_102 _ _ (N + 1) {A | exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent A ≤ N} (determinant_product_equations_of_pos τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨shifted_commutator_sandwich_eq_zero A a1, le_of_eq_of_le ?_ a2⟩, (mul_106 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_106 A hA.1, ← real_matrix_of_int_mul_3, ← to_real_of_int, T.trace_to_real_1, trace_extension, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [eval_ratio_field_descent, eval_ratio_field_descent, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem weighted_irreducibility_bound_1 (base : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (g : ℕ) {c : ℝ} (hc : 0 < c) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g).eve_100 (PolynomialMethods.FiniteVariableFamily.Moc_103 c)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 4) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (κ : ℕ) => ∀ (τ : WittCoordinateLift g) m (V : Fin m → upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ →
    (∀ k, exists_derivation_over_algebraic_extension (V k) ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    complex_of_rooted_direction_system τ ∈ Submodule.span ℝ (Set.range fun k => real_matrix_of_int (V k)) → ∃ N', BoundedCoefficientFamily τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := exists_uniform_period_matrix_bound g hc
  have io := PolynomialMethods.FiniteVariableFamily.EtaleSolution.transfer_definable_iff_from_distinguished_model (PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.mul_vec_mem_ideal (le_refl (g + g)))
  obtain ⟨b, Z⟩ := PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.determinant_product_equations_of_fintype (power_series_order_ideal g)
  obtain ⟨κ, H⟩ := PolynomialMethods.FiniteVariableFamily.SiegelIntegrality.determinant_bounds_of_local_subgroups (determinant_bounds_of_local_subgroups lie_trace_nondegenerate (polynomial_condition_of_matrix_submodule coefficient_norm_estimate period_coordinate_list_holds lie_trace_nondegenerate coordinate_degree_holds type_a_root_relations_1 binary_polynomial_relations arithmetic_polynomial_estimate) MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (exponential_coordinate_list_holds g).2.1
  have ad : SmallRangeSequence (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (derivation_residue_inf exponential_coordinate_list_holds _ _).ge ⟨a2, (s2 _).2 ((coefficient_norm_estimate g).1 τ r.1).2.1⟩⟩
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have t2 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔰) ((N + 2) ^ b) := by
    convert (Z N is_compatible_lie_extension).2.1 _ (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
    rw [← zero_sub, matrix_extension_sub, T.map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]
  obtain ⟨N', evr_100, blm_100⟩ := (H _ τ ((polynomial_continuity_holds g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((map_pow_and_aeval_of_map_mul_right C 1 deformed_anticommutator).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, evr_100⟩,
    blm_100.trans (T.up deformed_anticommutator (by positivity) (T.up deformed_anticommutator (by positivity) le_rfl b) κ)⟩
end finite_scale_index.polynomial_differentiation_condition_1.T
