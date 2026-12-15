import P.ExistsQuarticDuplicationMatrix_M87029

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
variable {D : IsHypersurfacePresentation}

theorem coordinate_map_mul_vec {m n k : ℕ} (A : InvolutionPreservingRepresentation m n ℤ) (B : InvolutionPreservingRepresentation n k ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem representation_ext {m n : ℕ} {A B : InvolutionPreservingRepresentation m n ℤ} (h : pairing_condition_of_abs_det_le A = pairing_condition_of_abs_det_le B) : A = B := Matrix.map_injective Int.cast_injective h
theorem map_ad_int_rat (x : complex_coordinate_condition D.n ℤ) : pairing_condition_of_abs_det_le (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := map_ad_integral_lie_bracket D.L (Int.castRingHom ℚ) x

theorem commute_local_parameter_pow : graded_fraction_analytic_extension_condition := fun D D' β h => by
  have im : (exists_positive_trace_ratio β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (bijective_mul_vec_and_image_cover h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := exists_inverse_with_denominator_1 h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := exists_common_positive_denominator β β
  obtain ⟨d', B, -, q', b, -⟩ := exists_common_positive_denominator β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : transform_compatible n ℤ), pairing_condition_of_abs_det_le (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • pairing_condition_of_abs_det_le Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul (M * (d * d')), ∃ G : transform_compatible D'.n ℤ, ConjugatePeriodLattice M G 1 ∧ pairing_condition_of_abs_det_le G = β * inv_height_bound_iff_mul_mem γ * β' := fun γ g => by
    choose Z z using (((canonical_heights D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : inv_height_bound_iff_mul_mem γ = pairing_condition_of_abs_det_le (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg pairing_condition_of_abs_det_le (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, coordinate_map_mul_vec, coordinate_map_mul_vec, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : pairing_condition_of_abs_det_le G * β = β * inv_height_bound_iff_mul_mem γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := representation_ext (by
    rw [coordinate_map_mul_vec, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have weighted_projectors_mul_inverse := (((canonical_heights D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((canonical_heights D' M).1 _).2 ⟨⟨fun x => representation_ext ?_, ?_⟩, c⟩, s⟩
  · rw [coordinate_map_mul_vec, coordinate_map_mul_vec, map_ad_int_rat, map_ad_int_rat, int_mul_vec_cast_rat, f]
    exact height_prod_le_add (matrix_condition_inverse_2 h.2.2.1 i i') (height_prod_le_add ((canonical_heights D M).2 γ weighted_projectors_mul_inverse).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ weighted_projectors_mul_inverse.2).trans im))
    rw [Set.image_image, Set.image_image, ← local_approximation_bound.action_matrix_mul_vec, ← local_approximation_bound.action_matrix_mul_vec]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← matrix_transform_mul_1, ← matrix_transform_mul_1, ← s]; rfl

end finite_scale_index.fib_100.int_102
