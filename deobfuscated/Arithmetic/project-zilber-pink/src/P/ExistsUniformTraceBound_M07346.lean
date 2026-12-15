import P.MatrixBoundsOfEntrywiseApprox_M80036

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem mul_mem_of_gap_induction (a b : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (a * b) Y = cont_diff_at_complex_linear_apply a (cont_diff_at_complex_linear_apply b Y) := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem kronecker_apply_1 (P Q Y : upper_half_plane_relation g R) : cont_diff_at_complex_linear_apply (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem matrix_action_single_1 (v : HomogeneousDerivationPolynomial g R) (p q : power_series_order_ideal g × power_series_order_ideal g) : cont_diff_at_complex_linear_apply v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [cont_diff_at_complex_linear_apply, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem eq_transpose_of_trace_pairing {a b : HomogeneousDerivationPolynomial g R} (h : ∀ Y Z : upper_half_plane_relation g R, (Yᵀ * cont_diff_at_complex_linear_apply a Z).trace = (Zᵀ * cont_diff_at_complex_linear_apply b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    matrix_action_single_1, matrix_action_single_1] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem real_matrix_of_int_mul_3 (A B : Matrix κ κ ℤ) : real_matrix_of_int (A * B) = real_matrix_of_int A * real_matrix_of_int B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem exists_idempotent_of_prime_components {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem trace_bound_of_matrix_inequality (s1 : coordinate_degree_condition) (det_102 : obs_100) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), DifferentialHeightData c Q χ → 0 < ν → (real_matrix_of_int A)ᵀ * Q = ε • (Q * real_matrix_of_int A) →
    ε * (real_matrix_of_int A * real_matrix_of_int A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := det_102 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem exi_114 (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (det_102 : obs_100) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), DifferentialHeightData c Q χ → DifferentialHeightData c Q' χ' → 0 < ν → Q * real_matrix_of_int B' = (Q' * real_matrix_of_int B)ᵀ →
    2 * (real_matrix_of_int B' * real_matrix_of_int B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := trace_bound_of_matrix_inequality (κ := κ ⊕ κ) s1 det_102 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : real_matrix_of_int (fromBlocks 0 B' B 0) = fromBlocks 0 (real_matrix_of_int B') (real_matrix_of_int B) 0 := by
    simp [real_matrix_of_int, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((mul_vec_eq_zero_of_det_ne_zero κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (real_matrix_of_int B), two_mul] using h2

end

theorem wt (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (determinant_product_equations_of_pos : binary_relation_polynomials) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : WittCoordinateLift g,
    Med_100 c τ → ∃ χ, DifferentialHeightData c' (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := determinant_product_equations_of_pos g c hc
  obtain ⟨b, hb, H'⟩ := s1 (power_series_order_ideal g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((mul_vec_eq_zero_of_det_ne_zero _ _ _ _ _ this ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem real_matrix_inv_mul (γ : GermExpressionBound g) : real_matrix_of_int γ⁻¹.1 * real_matrix_of_int γ.1 = 1 := by
  rw [← real_matrix_of_int_mul_3, inverse_product_iterate_bound]
  exact Matrix.map_one _ (by simp) (by simp)

theorem symplectic_action_mem_and_intertwine (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = real_matrix_of_int γ.1 * complex_of_rooted_direction_system τ * real_matrix_of_int γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, to_real_of_int, inv_eq_left_inv (real_matrix_inv_mul γ)]

theorem place_specialization_mul_1 (γ : GermExpressionBound g) {W : upper_half_plane_relation g ℝ} (h : PlaceSpecialization W) : PlaceSpecialization (real_matrix_of_int γ.1 * W * real_matrix_of_int γ⁻¹.1) := by
  have k : ∀ γ : GermExpressionBound g, (real_matrix_of_int γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * real_matrix_of_int γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg real_matrix_of_int this
    rwa [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, ← to_real_of_int (J _ _), map_symplectic_form_rat_1, symplectic_form_to_real] at this
  have shifted_commutator_sandwich_eq_zero := k γ⁻¹
  rw [inv_inv] at shifted_commutator_sandwich_eq_zero
  rw [PlaceSpecialization] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (real_matrix_of_int γ⁻¹.1)ᵀ * (h * real_matrix_of_int γ⁻¹.1 + Wᵀ * k γ) -
    shifted_commutator_sandwich_eq_zero * (W * real_matrix_of_int γ⁻¹.1)

theorem exists_spanning_families_of_power_bound (h1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {W : upper_half_plane_relation g ℝ} (hW : PlaceSpecialization W) (Y : upper_half_plane_relation g ℝ) :
    (Yᵀ * (finite_type_of_open_fiber_point τ * W * (finite_type_of_open_fiber_point τ)⁻¹ᵀ)).trace = (complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ * Y).trace := by
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : upper_half_plane_relation g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : upper_half_plane_relation g ℝ, PlaceSpecialization A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) (by
    rw [finite_type_of_open_fiber_point]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * derivation_coordinate_eq_sum * J (Fin g) ℝ - w), finite_type_of_open_fiber_point]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ deriv_eq_sub_base_value, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem integral_relation_of_submodule_bounds (h1 : coefficientNorm_1) (h2 : nondegenerate_matrix_conditions) (h_loc_6392 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (determinant_product_equations_of_pos : binary_relation_polynomials) (det_102 : obs_100)
    (h_arg_6773 : multivariate_relation_bound_1) : analytic_subfield_condition_6 := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos hc
  obtain ⟨C, H⟩ := exi_114 (κ := power_series_order_ideal g × power_series_order_ideal g) s1 mul_vec_eq_zero_of_det_ne_zero det_102 hc'
  refine ⟨C * (2 * (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, tez_100⟩ := w τ r
  obtain ⟨χ', twm_100⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ : (∀ Y, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y ∈ derivation_residue_set 𝔷) ∧ (∀ Y ∈ derivation_residue_set 𝔷, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * Z).trace = (Y * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Z).trace) ∧ _ := q D v p
  have padic_field_derivation : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have exists_bounded_integer_kernel_generators : ∀ P Q : upper_half_plane_relation g ℤ, real_matrix_of_int (P ⊗ₖ Qᵀ) = real_matrix_of_int P ⊗ₖ (real_matrix_of_int Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have ist_101 := real_matrix_inv_mul γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1) * D ^ 2) tez_100 twm_100 (by positivity) (eq_transpose_of_trace_pairing fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← matrix_action_single_1 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), mul_mem_of_gap_induction, kronecker_apply_1, transpose_transpose, ← mul_assoc C] at this
  · simp only [real_matrix_of_int_mul_3, exists_bounded_integer_kernel_generators, mul_mem_of_gap_induction, kronecker_apply_1, transpose_transpose]
    rw [exists_spanning_families_of_power_bound h1 r.1 (specialization_of_upper_half_plane hz.2.1 (bracket_quadratic_form_le _)), exists_spanning_families_of_power_bound h1 r'.1 (place_specialization_mul_1 γ (specialization_of_upper_half_plane hz.2.1 (bracket_quadratic_form_le _))), symplectic_action_mem_and_intertwine h2 γ hw.1]
    have k : ∀ W ∈ derivation_residue_set 𝔷, (complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ) * W = W * (complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ) := fun W hW => ad_mul_vec_eq_zero_of_mem (fun B hB =>
      (ad_mul_vec_eq_zero_of_mem (fun A hA => by rw [← to_real_mul, ← to_real_mul, hc A hA B hB]) hw.2).symm) hW
    have shifted_commutator_sandwich_eq_zero : ∀ W ∈ derivation_residue_set 𝔷, complex_of_rooted_direction_system τ' * W * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - complex_of_rooted_direction_system τ' * k W hW +
        k W hW * complex_of_rooted_direction_system τ' - k _ (ad_stable_of_generators hz hW)
    have mul_106 : ∀ Y Z, D * (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * complex_of_rooted_direction_system τ * Z).trace =
        (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← eva_104, definable_formula_exists_arrays _ (q0 _ (bracket_quadratic_form_le Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ padic_field_derivation.ne' ?_
    rw [mul_106, trace_mul_comm, ← mul_106, ← shifted_commutator_sandwich_eq_zero _ (bracket_quadratic_form_le Y), ← mul_assoc _ _ (real_matrix_of_int γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * real_matrix_of_int γ⁻¹.1 * real_matrix_of_int γ.1 = x from fun x => by
      rw [mul_assoc, ist_101, mul_one]]
  · have e : real_matrix_of_int v * real_matrix_of_int v = (D : ℝ) • real_matrix_of_int v := Matrix.ext fun p q => by
      rw [← matrix_action_single_1 (real_matrix_of_int v * real_matrix_of_int v), mul_mem_of_gap_induction, definable_formula_exists_arrays _ (bracket_quadratic_form_le _), Matrix.smul_apply, matrix_action_single_1, Matrix.smul_apply]
    have := exists_idempotent_of_prime_components (P := (D : ℝ)⁻¹ • real_matrix_of_int v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ padic_field_derivation.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ padic_field_derivation] at this
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, exists_bounded_integer_kernel_generators, exists_bounded_integer_kernel_generators, mul_assoc (real_matrix_of_int v), ← mul_assoc _ _ (real_matrix_of_int v), ← mul_kronecker_mul,
      ← transpose_mul, ist_101, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this padic_field_derivation.le]

end SiegelGeometry.finite_place_chordal_distance_properties.T
