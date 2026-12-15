import P.ExistsAnalyticInverseAdd_M88378
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem ideal_point_iff_norm_bounds : polynomial_ideal_point_set_condition D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem polynomial_ideal_point_set_condition.exi_106 (h : polynomial_ideal_point_set_condition D α) : polynomial_ideal_point_set_condition D (-α) := ideal_point_iff_norm_bounds.2 ⟨h.1, fun i j => ((ideal_point_iff_norm_bounds.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem polynomial_ideal_point_set_condition.trdeg_of_independent_coordinate_polynomials (h : polynomial_ideal_point_set_condition D α) : polynomial_ideal_point_set_condition D αᵀ := ideal_point_iff_norm_bounds.2 ⟨h.1, fun i j => (ideal_point_iff_norm_bounds.1 h).2 j i⟩
theorem polynomial_ideal_point_set_condition.fg_adjoin_and_is_transcendence_basis (h : polynomial_ideal_point_set_condition D α) (h' : polynomial_ideal_point_set_condition D β) : polynomial_ideal_point_set_condition D (α - β) := ideal_point_iff_norm_bounds.2 ⟨h.1, fun i j => ((ideal_point_iff_norm_bounds.1 h).2 i j).elim fun z e =>
  ((ideal_point_iff_norm_bounds.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem polynomial_ideal_point_set_condition.hol_100 (h : polynomial_ideal_point_set_condition D α) {q : ℕ} (q0 : 0 < q) : polynomial_ideal_point_set_condition (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem polynomial_ideal_point_set_condition.galois_prime_set_estimate (h : polynomial_ideal_point_set_condition D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : polynomial_ideal_point_set_condition D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem ideal_point_zero (h : 0 < D) : polynomial_ideal_point_set_condition D (0 : Matrix m n ℚ) := ideal_point_iff_norm_bounds.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem ideal_point_one [DecidableEq n] (h : 0 < D) : polynomial_ideal_point_set_condition D (1 : Matrix n n ℚ) :=
  ideal_point_iff_norm_bounds.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem standard_symplectic_ideal_point : polynomial_ideal_point_set_condition 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ polynomial_ideal_point_set_condition.int _
theorem ideal_point_combination {D : ℕ} {γ : upper_half_plane_relation g ℚ} {b : is_admissible_matrix.is_projective_tensor_power g r ℚ} {c : IteratedIdealBounds r ℚ} (h1 : polynomial_ideal_point_set_condition D γ) (h2 : polynomial_ideal_point_set_condition D b) (h3 : polynomial_ideal_point_set_condition D c) :
    polynomial_ideal_point_set_condition (2 * D * D) (rel_index_bound_and_finite_cover γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (ideal_point_iff_norm_bounds.1 (h1.galois_prime_set_estimate p (dvd_mul_left _ _))).2
  have a2 := (ideal_point_iff_norm_bounds.1 (h2.galois_prime_set_estimate p (dvd_mul_left _ _))).2
  have a3 := (ideal_point_iff_norm_bounds.1 (((h2.trdeg_of_independent_coordinate_polynomials.mul standard_symplectic_ideal_point).mul h1).exi_106.galois_prime_set_estimate p ⟨2, by ring⟩)).2
  have le_one_sub_inv_mul := (ideal_point_iff_norm_bounds.1 ((h3.galois_prime_set_estimate p (dvd_mul_left _ _)).fg_adjoin_and_is_transcendence_basis ((((h2.trdeg_of_independent_coordinate_polynomials.mul standard_symplectic_ideal_point).mul h2).hol_100 two_pos).galois_prime_set_estimate p ⟨1, by ring⟩))).2
  have iterate_two_pow_le_ack := (ideal_point_iff_norm_bounds.1 (ideal_point_one (n := Fin r) p)).2
  refine ideal_point_iff_norm_bounds.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective y
  rw [rel_index_bound_and_finite_cover, specialize_block_matrix]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, iterate_two_pow_le_ack x y, le_one_sub_inv_mul x y, ⟨0, by simp⟩, ⟨0, by simp⟩, iterate_two_pow_le_ack x y]

section
variable (E : Ext) {γ : upper_half_plane_relation g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_admissible_matrix.is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem group_condition_of_symmetric : map_matrix_projector_formulas (rel_index_bound_and_finite_cover γ b c) := (((E.scaled_det_eq_of_mem_span.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem symmetric_period_translation {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T ∈ theta_coordinate_value_pow_four_transform g r ∧
    local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = upper_half_plane_action γ (local_component_lifting T) ∧ elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b ∧
    is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) := by
  obtain ⟨m1, -, ad_cube_apply_eq_ad_apply, -⟩ := E.scaled_det_eq_of_mem_span
  obtain ⟨e, s, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hT
  have x := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (local_component_lifting T) hT.2).1 (toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, le_one_sub_inv_mul⟩
theorem common_denominator_conjugate (t : ℚ) {a : upper_half_plane_relation g ℚ} (ha : PlaceSpecialization a) (v : is_admissible_matrix.is_projective_tensor_power g r ℚ) (S : IteratedIdealBounds r ℚ) :
    rel_index_bound_and_finite_cover γ b c * bounded_aeval_of_common_denominator t a v S * (rel_index_bound_and_finite_cover γ b c)⁻¹ = bounded_aeval_of_common_denominator t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + bilinear_operation_bound b (γ * v) - (2 : ℚ)⁻¹ • bilinear_operation_bound b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.scaled_det_eq_of_mem_span.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (group_condition_of_symmetric E hγ b hc).1)]
end
end is_admissible_matrix.PointedDifferentialAlgebra
