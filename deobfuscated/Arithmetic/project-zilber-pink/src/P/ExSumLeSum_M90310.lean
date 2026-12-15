import P.NormKernelDescent_M23524
import P.IsTermConditionalProd_M33718

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open is_admissible_matrix.PointedDifferentialAlgebra (valuation_nat_eq_one_of_comap_eq)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization pairing_condition_of_abs_det_le)
variable {g r : ℕ}

lemma mul_vec_flatten {R : Type} [CommRing R] (A : upper_half_plane_relation g R) (y : is_admissible_matrix.is_projective_tensor_power g r R) : norm_sq_mul_pow_le_sum_of_squares (Fin r) A *ᵥ valuation_nat_eq_one_of_comap_eq y = valuation_nat_eq_one_of_comap_eq (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, valuation_nat_eq_one_of_comap_eq, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma tensor_coordinate_dot_product {R : Type} [CommRing R] (u y : is_admissible_matrix.is_projective_tensor_power g r R) : valuation_nat_eq_one_of_comap_eq u ⬝ᵥ valuation_nat_eq_one_of_comap_eq y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, valuation_nat_eq_one_of_comap_eq, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma trace_skew_difference {χ : IteratedIdealBounds r ℚ} (auxiliary_polynomial_substitution_1 : χᵀ = χ) (w u : is_admissible_matrix.is_projective_tensor_power g r ℚ) :
    (χ * bilinear_operation_bound w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [bilinear_operation_bound, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, auxiliary_polynomial_substitution_1, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma iterated_ideal_character_bound {τ : WittCoordinateLift g} {D : ℕ} {P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} (h : PointedDifferentialAlgebra.witt_matrix_condition τ D P)
    {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} (hU : ∀ w, w ∈ U ↔ PointedDifferentialAlgebra.ThetaLevelHypotheses D P w) {χ : IteratedIdealBounds r ℤ} (hχ : tensor_subspace_condition χ U) {w : is_admissible_matrix.is_projective_tensor_power g r ℚ}
    (hw : w ∈ U) : pairing_condition_of_abs_det_le P *ᵥ valuation_nat_eq_one_of_comap_eq (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have exists_uniform_fixed_space_bounds : ∀ X : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, pairing_condition_of_abs_det_le X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have analytic_bound_of_sum : pairing_condition_of_abs_det_le (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℚ) := by
    rw [← map_symplectic_form_rat]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : pairing_condition_of_abs_det_le P * pairing_condition_of_abs_det_le P = (D : ℚ) • pairing_condition_of_abs_det_le P := by
    rw [exists_uniform_fixed_space_bounds, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (pairing_condition_of_abs_det_le P)ᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℚ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℚ) * pairing_condition_of_abs_det_le P := by
    have := congrArg pairing_condition_of_abs_det_le h.2.2.1
    rwa [exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, map_mul, map_mul, ← exists_uniform_fixed_space_bounds (norm_sq_mul_pow_le_sum_of_squares _ _), analytic_bound_of_sum] at this
  have auxiliary_polynomial_substitution_1 : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℚ) *ᵥ (pairing_condition_of_abs_det_le P *ᵥ valuation_nat_eq_one_of_comap_eq (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (pairing_condition_of_abs_det_le P *ᵥ x) (i, j))).2 (by
      change pairing_condition_of_abs_det_le P *ᵥ (pairing_condition_of_abs_det_le P *ᵥ x) = (D : ℚ) • pairing_condition_of_abs_det_le P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mul_vec_flatten]
    refine (tensor_coordinate_dot_product (of fun i j => (pairing_condition_of_abs_det_le P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((trace_skew_difference auxiliary_polynomial_substitution_1 _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : upper_half_plane_relation g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → upper_half_plane_relation g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma theta_level_character_condition {τ : WittCoordinateLift g} {D : ℕ} {P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ} (h : PointedDifferentialAlgebra.witt_matrix_condition τ D P)
    {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} (hU : ∀ w, w ∈ U ↔ PointedDifferentialAlgebra.ThetaLevelHypotheses D P w) {χ : IteratedIdealBounds r ℤ} (hχ : tensor_subspace_condition χ U) {w : is_admissible_matrix.is_projective_tensor_power g r ℝ}
    (hw : w ∈ extend_matrix_subspace ℝ U) : MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) *ᵥ valuation_nat_eq_one_of_comap_eq w = (D : ℝ) • valuation_nat_eq_one_of_comap_eq w ∧ 
      MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) *ᵥ valuation_nat_eq_one_of_comap_eq (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℝ, valuation_nat_eq_one_of_comap_eq (a + b) = valuation_nat_eq_one_of_comap_eq a + valuation_nat_eq_one_of_comap_eq b := fun _ _ => rfl
  have abs_sum_le_of_forall_le : ∀ (t : ℝ) (a : is_admissible_matrix.is_projective_tensor_power g r ℝ), valuation_nat_eq_one_of_comap_eq (t • a) = t • valuation_nat_eq_one_of_comap_eq a := fun _ _ => rfl
  have v0 : valuation_nat_eq_one_of_comap_eq (0 : is_admissible_matrix.is_projective_tensor_power g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, MatrixSubmoduleGeometry.exists_positive_trace_ratio, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (iterated_ideal_character_bound h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, valuation_nat_eq_one_of_comap_eq, MatrixSubmoduleGeometry.exists_positive_trace_ratio, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, abs_sum_le_of_forall_le, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma ex_ne_zero (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma ex_sum_le_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma sum_quadratic_eq_trace (s : WittCoordinateLift r) (A : IteratedIdealBounds r ℤ) : ∑ j, integral_matrix_cast_eq s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : number_field_galois_condition_1) : PointedDifferentialAlgebra.projective_specialization_condition := by
  intro E h0 h1 eventually_residue_span_bound proj_comp_smul_add mixed_sum_le_cube cont_diff_at_smul_fderiv_apply dg g
  refine PointedDifferentialAlgebra.supported_mono_of_le (derivation_bound_of_polynomial_system E h0 h1 mixed_sum_le_cube cont_diff_at_smul_fderiv_apply dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, proj_comp_smul_add⟩ := proj_comp_smul_add g r
  obtain ⟨c₁, b₁⟩ := (PointedDifferentialAlgebra.IntegralFieldRealization.exists_rescaled_parameter_bounds.add (((((PointedDifferentialAlgebra.IntegralFieldRealization.const 4).mul ((PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of.pow e).pow 2)).mul PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of).add PointedDifferentialAlgebra.IntegralFieldRealization.exists_rescaled_parameter_bounds).pow c)).add
    ((((PointedDifferentialAlgebra.IntegralFieldRealization.const (2 * r * c)).mul ((((PointedDifferentialAlgebra.IntegralFieldRealization.const r).mul PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of).pow 2).add PointedDifferentialAlgebra.IntegralFieldRealization.tendsto_of_flat_valuation_transfer)).mul (PointedDifferentialAlgebra.IntegralFieldRealization.const (C + 2))).add
      ((PointedDifferentialAlgebra.IntegralFieldRealization.exists_rescaled_parameter_bounds.mul (PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of.pow e)).pow (Fintype.card (power_series_order_ideal g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 specialize_first_variable sp st mem => ?_⟩
  have hT := pt.1
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  have pol_105 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have exists_uniform_period_bound_1 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at exists_uniform_period_bound_1
  obtain ⟨D, P, hD, pj, hU⟩ := proj_comp_smul_add _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have padic_field_derivation := pj.1
  have h_loc_21417 : (D : ℝ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have eva_104 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (power_series_order_ideal g × Fin r) := by positivity
  have definable_exists_finite_coefficient_data : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have normal_level_polynomial_bound : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_arg_12078 => ?_⟩
  have a1 : MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) - (D : ℝ) • 1 := by
    ext i j
    simp only [MatrixSubmoduleGeometry.exists_positive_trace_ratio, pairing_condition_of_abs_det_le, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have recursive_bound_iff_norm_le : ∀ {R : Type} [CommRing R] (A : upper_half_plane_relation g R), norm_sq_mul_pow_le_sum_of_squares (Fin r) (-A) = -norm_sq_mul_pow_le_sum_of_squares (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_loc_2974, key⟩ := eventually_residue_span_bound.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨padic_field_derivation, by
    have projection_eq_of_bracket_eq_zero : Pᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [recursive_bound_iff_norm_le, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, projection_eq_of_bracket_eq_zero]
    rw [pj.2.2.1]; module, by
    have : norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system (local_component_lifting T)) * MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) = MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system (local_component_lifting T)) := pj.2.2.2
    change _ * MatrixSubmoduleGeometry.exists_positive_trace_ratio _ = MatrixSubmoduleGeometry.exists_positive_trace_ratio _ * _
    rw [a1, recursive_bound_iff_norm_le]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show is_admissible_matrix.exists_positive_trace_ratio (pairing_condition_of_abs_det_le ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have is_compatible_lie_extension : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_arg_718, fd, le, scaled_product_le, rational_box_approximation_of_definable_1, level_integer_value, int_109, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero is_compatible_lie_extension)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have exi_122 : ∀ i j, exists_positive_trace_ratio (projective_realization_bound q v₀) i j = v₀ i j / q := fun i j => by simp [exists_positive_trace_ratio, projective_realization_bound, div_eq_inv_mul]
  have prod_map_permuted_ratio : ∀ (A : IteratedIdealBounds r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : power_series_order_ideal g × Fin r → ℤ,
      AffineRelationSystem k' Z (r * a) (r * a) ((∏ j, PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq N' fun i => x (i, j)) (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T))
        fun i => valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := AffineRelationSystem.witt_filtration_finset_prod (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => weight_lt_of_boundary_bound (local_component_lifting T) (exists_fraction_of_adjoin_eq N' fun i => x (i, j)) ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) *ᵥ mixed_monomial_coordinate fun i => A i j) *
        ex (integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := exists_fraction_at_level d is_compatible_lie_extension fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := exists_fraction_at_level (N := q * 1) ⟨4 * D ^ 2, by ring⟩ is_compatible_lie_extension (v₀ *ᵥ fun i => A i j)
      rw [← inverse_matrix_mul_vec_cast v₀ exi_122, is_algebraic_of_polynomial_relation] at e2
      rw [exists_bounded_homogeneous_matrix, exponential_pairing_identity, e1, e2, ← reduce_vector_add, mul_div_assoc]
      exact AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (phase_pow_eq_one_1 is_compatible_lie_extension _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum_le_sum, ← Finset.sum_div] at this
    simp only [norm_trace_restriction_lt_one]
    exact this
  have exists_rational_intertwiner_of_weight_vanishing := ((finite_place_chordal_distance_properties.finite_bound_of_coefficient_norm E.fr.coefficient_norm_4 E.fr.absolute_value_compatibility_15 (finite_place_chordal_distance_properties.is_term_conditional_prod E.fr.coefficient_norm_4) g).2 _ hτ).1
  have h_loc_13746 := nz _ _ _ _ g exists_rational_intertwiner_of_weight_vanishing (finite_place_chordal_distance_properties.valuation_bound_mapped_linear_sum g _ hτ)
  have two : ∀ A B : IteratedIdealBounds r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • MatrixSubmoduleGeometry.exists_positive_trace_ratio (pairing_condition_of_abs_det_le P) - (D : ℝ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ AffineRelationSystem k' Z (r * a) (r * a) F ∧
      AffineRelationSystem k' Z (r * a + (Finset.univ : Finset (power_series_order_ideal g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_loc_13746 fun i => valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, shifted_commutator_sandwich_eq_zero⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have mul_106 := shifted_commutator_sandwich_eq_zero (valuation_nat_eq_one_of_comap_eq ((elliptic_quotient_parameter T + exists_positive_trace_ratio (projective_realization_bound q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at mul_106
    refine ⟨_, _, ?_, prod_map_permuted_ratio B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      AffineRelationSystem.pol_100 _ fun m => AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prod_map_permuted_ratio A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ex_ne_zero _)) (pow_ne_zero _ h_arg_718)
      have : exists_fraction_of_adjoin_eq 2 (fun i => ((η j i : ℕ) : ℤ)) = MatrixSubmoduleGeometry.mat_110 (η j) := by ext i; simp [exists_fraction_of_adjoin_eq, MatrixSubmoduleGeometry.mat_110]
      rw [this]; exact mul_ne_zero (exists_exponent_sub_ne_zero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← mul_106]
      ring
  obtain ⟨r1, r2⟩ := theta_level_character_condition pj hU hχ mem
  have va : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℝ, valuation_nat_eq_one_of_comap_eq (a + b) = valuation_nat_eq_one_of_comap_eq a + valuation_nat_eq_one_of_comap_eq b := fun _ _ => rfl
  have abs_sum_le_of_forall_le : ∀ a b : is_admissible_matrix.is_projective_tensor_power g r ℝ, valuation_nat_eq_one_of_comap_eq (a - b) = valuation_nat_eq_one_of_comap_eq a - valuation_nat_eq_one_of_comap_eq b := fun _ _ => rfl
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ (R : Type) [CommRing R] (A : IteratedIdealBounds r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have def_101 : ∀ i j, |(1 : IteratedIdealBounds r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, fixed_subfield, uniform_polynomial_criterion_bind, h_mem_741, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [def_101 i j, h_arg_12078 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [def_101 i j, h_arg_12078 i j])) (by
      rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_add, map_sub, map_one, ← prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), abs_sum_le_of_forall_le,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_loc_21417]
      module)
  obtain ⟨F', G', constraint_indicator_product, h_arg_14834, h_arg_241, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ex_ne_zero _)] at e2
  have auxiliary_polynomial_substitution_1 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)).trace +
      (∑ j, integral_matrix_cast_eq (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_quadratic_eq_trace, sum_quadratic_eq_trace, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ℂ (1 - χ), map_add, map_sub, map_one, ← prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
    simp only [transpose_add, transpose_sub, transpose_one, auxiliary_polynomial_substitution_1, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (exists_bounded_homogeneous_matrix T (projective_realization_bound q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add, ← mul_assoc, mul_left_inj' (ex_ne_zero _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨pairing_mul_vec_eq_dot, ht⟩ := exists_projector_height_le (k := k') (x := ![1, β]) h1 level_integer_value (mul_ne_zero (mul_ne_zero h_loc_2974 constraint_indicator_product) fixed_subfield)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact h_arg_241.mul uniform_polynomial_criterion_bind, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_mem_741.mul h_arg_14834⟩)
  have := pt.2.1
  have p0 := complex_vector_height_nonneg h0 (parametric_data_of_nonzero h0 (ne T hT) pt.2.2.2.1).2
  have h_loc_9953 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast specialize_first_variable.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, scaled_product_le.trans (Nat.mul_le_mul_left _ ?_), by simpa using pairing_mul_vec_eq_dot 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have definable_formula_exists_arrays : ((Finset.univ : Finset (power_series_order_ideal g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (power_series_order_ideal g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have complex_linear_part_basis : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [complex_linear_part_basis, Nat.cast_add C] at exists_uniform_period_bound_1
    generalize r * a = b at ht exists_uniform_period_bound_1
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exists_uniform_period_bound_1 (by linarith))
    have := mul_le_mul_of_nonneg_left int_109 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg eva_104 p0, mul_nonneg definable_exists_finite_coefficient_data p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end is_admissible_matrix.ArithmeticMatrixTheory
