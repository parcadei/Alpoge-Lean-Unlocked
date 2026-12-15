import P.EquivariantCoordinateAlgebra_M96394

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem to_real_sub (A B : upper_half_plane_relation g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem to_real_add (A B : upper_half_plane_relation g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem to_real_rat_smul (c : ℚ) (A : upper_half_plane_relation g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem trace_to_real_1 (A : upper_half_plane_relation g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem symplectic_form_to_real : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_extension_sub (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A - B) = exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B := by ext; simp [exists_derivation_over_algebraic_extension]
theorem derivation_extension_subadditive (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A + B) = exists_derivation_over_algebraic_extension A + exists_derivation_over_algebraic_extension B := by ext; simp [exists_derivation_over_algebraic_extension]
theorem rational_matrix_int_smul (c : ℤ) (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (c • A) = (c : ℚ) • exists_derivation_over_algebraic_extension A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem trace_extension (A : upper_half_plane_relation g ℤ) : (exists_derivation_over_algebraic_extension A).trace = (A.trace : ℤ) := by simp [exists_derivation_over_algebraic_extension, trace]
theorem map_symplectic_form_rat_1 : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem integral_matrix_transform_injective {A B : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension A = exists_derivation_over_algebraic_extension B) : A = B := Matrix.ext fun i j => by
  simpa [exists_derivation_over_algebraic_extension] using congrFun (congrFun h i) j
theorem to_real_of_int (A : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension A) = real_matrix_of_int A := by ext; simp [toR, exists_derivation_over_algebraic_extension, real_matrix_of_int]

theorem eval_weighted_homogeneous_scale (A : upper_half_plane_relation g ℚ) : ∃ (m : ℤ) (B : upper_half_plane_relation g ℤ), (m : ℚ) ≠ 0 ∧ exists_derivation_over_algebraic_extension B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : power_series_order_ideal g × power_series_order_ideal g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [exists_derivation_over_algebraic_extension] using hc (i, j)⟩

variable {𝔩 h_arg_6425 : Lie g} {τ : WittCoordinateLift g} {Y Z : upper_half_plane_relation g ℝ}

theorem mul_vec_mem_of_generators {P : Submodule ℝ (upper_half_plane_relation g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : derivation_residue_set 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem mem_real_span_of_rational_duals {A} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem derivation_residue_set_mono_1 (h : 𝔩 ≤ h_arg_6425) : derivation_residue_set 𝔩 ≤ derivation_residue_set h_arg_6425 := mul_vec_mem_of_generators fun _ hA => mem_real_span_of_rational_duals (h hA)
theorem ad_stable_of_generators (h : lie_subspace_compatible 𝔩 τ) (hY : Y ∈ derivation_residue_set 𝔩) : complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 :=
  mul_vec_mem_of_generators (P := (derivation_residue_set 𝔩).comap (LinearMap.mulLeft ℝ (complex_of_rooted_direction_system τ) - LinearMap.mulRight ℝ (complex_of_rooted_direction_system τ))) h.2.2 hY
theorem ad_mul_vec_eq_zero_of_mem (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ derivation_residue_set 𝔩) : Z * Y = Y * Z :=
  mul_vec_mem_of_generators (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_mul_eq_zero_of_mem (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ derivation_residue_set 𝔩) : (Z * Y).trace = 0 :=
  mul_vec_mem_of_generators (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem specialization_of_upper_half_plane (h : upper_half_plane_condition_1 𝔩) (hY : Y ∈ derivation_residue_set 𝔩) : PlaceSpecialization Y :=
  mul_vec_mem_of_generators (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [to_real_add, to_real_mul, to_real_mul, symplectic_form_to_real] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem derivation_residue_inf (h4 : exponential_coordinate_list) (𝔩 h_arg_6425 : Lie g) : derivation_residue_set (𝔩 ⊓ h_arg_6425) = derivation_residue_set 𝔩 ⊓ derivation_residue_set h_arg_6425 := by
  have := (h4 g).1 {𝔩, h_arg_6425}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_commutator_mul {R : Type} [CommRing R] (a b c : upper_half_plane_relation g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem symplectic_matrix_mul (τ : WittCoordinateLift g) : J (Fin g) ℝ * finite_type_of_open_fiber_point τ = complex_of_rooted_direction_system τ := by simp [finite_type_of_open_fiber_point, ← mul_assoc, J_squared]

end SiegelGeometry.finite_place_chordal_distance_properties.T
