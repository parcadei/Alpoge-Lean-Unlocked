import P.AffineRelationSystem_M14385
import P.WeightedIrreducibilityBounds_M73798

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization)
variable {g r : ℕ}

lemma lifted_coordinate_identity (E : Ext) (M : ℕ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (k : is_admissible_complex_matrix g r M) :
    co M T k = eigenvalue_valuation_eq_of_integral_left_mul T (exists_fraction_of_adjoin_eq M fun i => ((k.2 i : ℕ) : ℤ)) (mem_zero_locus_iff k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, eigenvalue_valuation_eq_of_integral_left_mul, exi_113]
  simp only [← cast_zero_locus_index, Rat.cast_intCast]
  congr 2
lemma symplectic_intertwining : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma map_symplectic_form_rat : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
lemma theta_series_translation (τ : WittCoordinateLift g) (x y z : power_series_order_ideal g → ℝ) {γ : upper_half_plane_relation g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-finite_closure_of_mul_sub_mul (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * PeriodUniformization (-J (Fin g) ℤ) x (finite_place_chordal_distance_properties.complex_series_value τ) (z + y) =
      ex ((-finite_closure_of_mul_sub_mul x z / 2 : ℝ) : ℂ) * weight_lt_of_boundary_bound τ (x + z) y := by
  have : finite_closure_of_mul_sub_mul (γ *ᵥ z) (γ *ᵥ y) = finite_closure_of_mul_sub_mul z y := by
    rw [finite_closure_of_mul_sub_mul, finite_closure_of_mul_sub_mul, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, norm_trace_restriction_lt_one, symmetric_theta_factorization, symmetric_theta_factorization, bilinear_add_right, bilinear_add_left, ← add_assoc, ← mul_assoc, ← mul_assoc, ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add,
    ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add]
  congr 2; push_cast; ring
lemma ex_div_pow_eq_one {N q : ℕ} (h : q ∣ N) (is_compatible_lie_extension : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, SiegelGeometry.ArithmeticMatrixTheory.quadratic_exp_invariant_int_shift, pow_mul, residue_factors_through_zmod n (SiegelGeometry.ArithmeticMatrixTheory.ex_one_div_is_primitive_root (left_ne_zero_of_mul is_compatible_lie_extension)).pow_eq_one, one_pow]

theorem norm_kernel_descent : PointedDifferentialAlgebra.matrix_lattice_condition := by
  intro E h0 h1 eventually_residue_span_bound mixed_sum_le_cube cont_diff_at_smul_fderiv_apply dg g
  refine PointedDifferentialAlgebra.supported_mono_of_le (derivation_bound_of_polynomial_system E h0 h1 mixed_sum_le_cube cont_diff_at_smul_fderiv_apply dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((PointedDifferentialAlgebra.IntegralFieldRealization.const (2 * M)).mul (PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of.pow 2)).add PointedDifferentialAlgebra.IntegralFieldRealization.exists_rescaled_parameter_bounds).pow c).add
    (((PointedDifferentialAlgebra.IntegralFieldRealization.const (c * (r ^ 2 + 1))).mul (PointedDifferentialAlgebra.IntegralFieldRealization.const (C + 1 + Fintype.card (is_admissible_complex_matrix g r M)))).add
      ((PointedDifferentialAlgebra.IntegralFieldRealization.exists_rescaled_parameter_bounds.mul PointedDifferentialAlgebra.IntegralFieldRealization.analytic_at_matrix_of).pow (Fintype.card (power_series_order_ideal g))))
  refine ⟨c₁, fun T k α D exists_integral_regular_representation exists_coordinate_slice_degree_lt_three ⟨padic_field_derivation, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.scaled_det_eq_of_mem_span.2.1 g r).1 ℚ).1 α).1 exists_coordinate_slice_degree_lt_three
  have hT := exists_integral_regular_representation.1
  have hτ : local_component_lifting T ∈ exi_130 g := hT.2
  obtain ⟨eT, h_loc_15320, -⟩ := (E.scaled_det_eq_of_mem_span.2.2.1 g r).1 T hT
  have e' := ((E.scaled_det_eq_of_mem_span.2.2.1 g r).2.1 _ hτ (elliptic_quotient_parameter T) _ h_loc_15320).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_loc_3463, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, matrix_submodule_bound_combined, -⟩ := (E.scaled_det_eq_of_mem_span.2.2.1 g r).2.1 _ hτ' (toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b)
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T))) (h_loc_15320.add (IsSymm.map
    ((hs.map _).add ((((E.scaled_det_eq_of_mem_span.1 g r).1 ℝ 0 0 0 0 0 (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have valuation_extension_condition_22 : (D : ℚ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have h_loc_21417 : (D : ℝ) ≠ 0 := by exact_mod_cast padic_field_derivation.ne'
  have en : ∀ p q, rel_index_bound_and_finite_cover γ b s (spe_100 g r p) (spe_100 g r q) = A (spe_100 g r p) (spe_100 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (spe_100 g r p)) (spe_100 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ valuation_extension_condition_22]
  let A₀ : upper_half_plane_relation g ℤ := of fun i j => A (spe_100 g r (.inl i)) (spe_100 g r (.inl j))
  let B : is_admissible_matrix.is_projective_tensor_power g r ℤ := of fun i j => A (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))
  let S : IteratedIdealBounds r ℤ := of fun i j => A (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j)))
  have a0 : exists_derivation_over_algebraic_extension A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ valuation_extension_condition_22]; rfl
  have exi_122 : ∀ i j, exists_positive_trace_ratio b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [exists_positive_trace_ratio, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, integral_matrix_cast_eq (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : exists_positive_trace_ratio s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((exists_positive_trace_ratio b)ᵀ * J (Fin g) ℝ * exists_positive_trace_ratio b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← symplectic_intertwining, exists_positive_trace_ratio, map_apply, this]
      simp only [toR, exists_positive_trace_ratio, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := alternating_pairing_swap (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m)
    rw [complex_quadratic_form_eq, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, dot_product_eq_symplectic_pairing,
      show finite_closure_of_mul_sub_mul (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) (exists_positive_trace_ratio b *ᵥ mixed_monomial_coordinate m) = 0 by linarith, smul_zero, add_zero]
    simp only [mixed_monomial_coordinate, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : upper_half_plane_relation g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have exists_uniform_fixed_space_bounds : ∀ X : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), symplectic_intertwining] at this
  have lift_compatibility_of_intertwining : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (exists_derivation_over_algebraic_extension A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have level_subgroup_of_matrix_and_polynomial : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : upper_half_plane_relation g ℤ) i j / D := fun i j => by
    have : toR (exists_derivation_over_algebraic_extension (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [exists_uniform_fixed_space_bounds, map_neg, map_mul, map_mul, ← exists_uniform_fixed_space_bounds (J _ _), map_symplectic_form_rat, tr, map_neg, map_mul, map_mul, ← tr (J _ _), symplectic_intertwining,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, exists_derivation_over_algebraic_extension, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_loc_21417]
  obtain ⟨σ, n, x, h_loc_2974, key⟩ := eventually_residue_span_bound.1 g A₀ D padic_field_derivation (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change exists_derivation_over_algebraic_extension _ = exists_derivation_over_algebraic_extension _
      have : exists_derivation_over_algebraic_extension A₀ᵀ = (exists_derivation_over_algebraic_extension A₀)ᵀ := rfl
      rw [exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, map_mul, map_mul, map_zsmul, ← exists_uniform_fixed_space_bounds, ← exists_uniform_fixed_space_bounds, ← exists_uniform_fixed_space_bounds, this, a0, map_symplectic_form_rat, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_loc_3463, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ lift_compatibility_of_intertwining))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_loc_21417] at key
  have is_compatible_lie_extension : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_arg_718, fd, le, scaled_product_le, rational_box_approximation_of_definable_1, level_integer_value, int_109, ok⟩ := V T k exists_integral_regular_representation (2 * M * D ^ 2) r (Finset.univ.image mem_zero_locus_iff)
    (Nat.pos_of_ne_zero is_compatible_lie_extension) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [mem_zero_locus_iff]
      · simp only [mem_zero_locus_iff, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 matrix_submodule_bound_combined
  obtain ⟨pairing_mul_vec_eq_dot, ht⟩ := exists_projector_height_le (k := k') h1 level_integer_value (div_ne_zero h_loc_2974 h_arg_718) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := exists_fraction_at_level (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := exists_fraction_at_level (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ mem_zero_locus_iff p.1)
    rw [← inverse_matrix_mul_vec_cast B exi_122, is_algebraic_of_polynomial_relation] at e2
    obtain ⟨a₃, spe_100⟩ := exists_fraction_at_level (N := D * (M * D)) ⟨2, by ring⟩ is_compatible_lie_extension (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← inverse_matrix_mul_vec_cast _ level_subgroup_of_matrix_and_polynomial] at spe_100
    have finite_prime_condition_of_max_valuation_diff : exists_fraction_of_adjoin_eq (M * D) a₁ + exists_fraction_of_adjoin_eq (M * D) a₂ = toR γ *ᵥ exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃ := by
      rw [← spe_100, mulVec_mulVec, lift_compatibility_of_intertwining, one_mulVec, reduce_vector_add]
    choose x' hx using fun m => exists_fraction_at_level (N := 2 * D ^ 2) ⟨M, by ring⟩ is_compatible_lie_extension (x m)
    have sh := exponential_pairing_identity (upper_half_plane_action γ (local_component_lifting T)) (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)) (mem_zero_locus_iff p.1)
    rw [e2, finite_prime_condition_of_max_valuation_diff, symmetric_theta_factorization _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, integral_matrix_cast_add (is_semisimple_ad_of_commuting T) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s)), add_div, s0,
      SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add] at sh
    have fin : σ / ϑ * co M (upper_half_plane_action (rel_index_bound_and_finite_cover γ b s) T) p = ∑ m, ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m)) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (eigenvalue_valuation_eq_of_integral_left_mul T (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m + a₃)) (mem_zero_locus_iff p.1) / ϑ)))) := by
      have bounded_relation_complexity_of_section_coordinate : exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) =
          exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s) + exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [lifted_coordinate_identity E M m', eigenvalue_valuation_eq_of_integral_left_mul, t1, t2, matrix_submodule_bound_combined, e1, bounded_relation_complexity_of_section_coordinate, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have shifted_commutator_sandwich_eq_zero := congrArg (· * (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-finite_closure_of_mul_sub_mul (toR γ *ᵥ exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) (toR γ *ᵥ elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)) / 2 : ℝ) : ℂ) *
        (ex (integral_matrix_cast_eq (is_semisimple_ad_of_commuting T) (mem_zero_locus_iff p.1) / 2) * ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃ + elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)))
      simp only [Finset.sum_mul] at shifted_commutator_sandwich_eq_zero
      refine Eq.trans (by ring) (shifted_commutator_sandwich_eq_zero.trans (Finset.sum_congr rfl fun m _ => ?_))
      have eval_product_coeff_relation : is_admissible_matrix.eval_product_coeff_relation (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := theta_series_translation (local_component_lifting T) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) (x' m)) (elliptic_quotient_parameter T *ᵥ mixed_monomial_coordinate (mem_zero_locus_iff p.1)) (exists_fraction_of_adjoin_eq (2 * M * D ^ 2) a₃) g2
      rw [eval_product_coeff_relation, hx, eigenvalue_valuation_eq_of_integral_left_mul, reduce_vector_add, ← integral_matrix_cast_eq]
      linear_combination (ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq (M * D) a₁) (exists_fraction_of_adjoin_eq (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (integral_matrix_cast_eq (is_semisimple_ad_of_commuting T) (mem_zero_locus_iff p.1) / 2) * ex ((mem_zero_locus_iff p.1 ⬝ᵥ S *ᵥ mem_zero_locus_iff p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact AffineRelationSystem.pol_100 _ fun m => AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, phase_pow_eq_one_1 (by positivity),
        one_pow]) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (ex_div_pow_eq_one ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1
          (ex_div_pow_eq_one ⟨M ^ 2, by ring⟩ N2 _) (AffineRelationSystem.coordinate_derivative_of_simple_root N2 rational_box_approximation_of_definable_1 (phase_pow_eq_one_1 is_compatible_lie_extension _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := exists_integral_regular_representation.2.1
  obtain ⟨al, h_loc_18757⟩ := parametric_data_of_nonzero h0 (ne T hT) exists_integral_regular_representation.2.2.2
  have p0 := complex_vector_height_nonneg h0 al
  have p1 := height_transform_le h0 h1 al h_loc_18757
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have norm_sq_mul_pow_le_sum_of_squares := (b₁ (D + 2) (by linarith)).2
  have bracket_quadratic_form_le : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have definable_formula_exists_arrays : ((Finset.univ : Finset (power_series_order_ideal g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (power_series_order_ideal g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht norm_sq_mul_pow_le_sum_of_squares
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at norm_sq_mul_pow_le_sum_of_squares
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have com_109 : (0 : ℝ) ≤ Fintype.card (is_admissible_complex_matrix g r M) := Nat.cast_nonneg _
  have eva_104 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (power_series_order_ideal g) := by positivity
  have definable_exists_finite_coefficient_data : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, scaled_product_le.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le exists_integral_regular_representation.2.2.1, pairing_mul_vec_eq_dot⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := bracket_quadratic_form_le.trans (le_trans (le_add_of_nonneg_right (by positivity)) norm_sq_mul_pow_le_sum_of_squares)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right norm_sq_mul_pow_le_sum_of_squares (by linarith))
    have := mul_le_mul_of_nonneg_left (int_109.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg eva_104 p0, mul_nonneg definable_exists_finite_coefficient_data p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 com_109]

end is_admissible_matrix.ArithmeticMatrixTheory
