import P.MatrixBoundsOfEntrywiseApprox_M73508
import P.FgAdjoinAndIsTranscendenceBasis_M44485
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
import P.FgAdjoinAndIsTranscendenceBasis_M04123
import P.ExistsBallEventuallyRegular_M33608
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_transform_bound_3 (exists_ball_eventually_regular matrix_derivative_condition_1 valuation_extension_hypothesis_5)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_of_matrix_base_change_mem matrix_condition_base_change_mul matrix_base_change_injective base_change_symplectic_form)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem neg_symplectic_trace_pos_1 (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {z : upper_half_plane_relation g ℝ} (h : z * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := SiegelGeometry.weighted_degree_sequence_condition.G.trace_transpose_mul_pos_1 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have blo_104 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) (by
    unfold finite_type_of_open_fiber_point; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - blo_104), transpose_transpose,
    show zᵀ * finite_type_of_open_fiber_point τ * z * -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold finite_type_of_open_fiber_point
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem valuation_extension_of_geometry (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (pair_eq_code_of_equality : MatrixSubmoduleGeometry.fixed_subfield) : valuation_extension_hypothesis_5 := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℝ := (Int.castRingHom ℝ).mapMatrix
  have h_loc_14883 : ∀ z, toR (exists_derivation_over_algebraic_extension z) = φ z := fun z => by ext i j; simp [toR, exists_derivation_over_algebraic_extension, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, scaled_corrections_mem_valuation_subring.val_mul_inv_val, map_one]
  let A : AddSubgroup (upper_half_plane_relation g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(exists_square_decomposition_of_quartic g).1, (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, h_loc_14883, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * complex_of_rooted_direction_system τ * e1
      + e1 * (complex_of_rooted_direction_system τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := scaled_corrections_mem_valuation_subring.den_mul_matrix_eq_one x
  have key := pair_eq_code_of_equality A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, scaled_corrections_mem_valuation_subring.inv_val_mul_val, mul_one] using this
    have a2 := congrArg exists_derivation_over_algebraic_extension a1
    rw [scaled_corrections_mem_valuation_subring.germ_value_mul, scaled_corrections_mem_valuation_subring.germ_value_mul, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := neg_symplectic_trace_pos_1 l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← scaled_corrections_mem_valuation_subring.map_matrix_symplectic_form (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := scaled_corrections_mem_valuation_subring.val_mul_inv_val γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← h_loc_14883, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def tensor_coordinate_equiv (g r : ℕ) (R : Type) [CommRing R] : (power_series_order_ideal g × Fin r → R) ≃ₗ[R] is_admissible_matrix.is_projective_tensor_power g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem tensor_coordinate_equiv_apply (x : power_series_order_ideal g × Fin r → R) (p j) : tensor_coordinate_equiv g r R x p j = x (p, j) := rfl
theorem tensor_coordinate_mul_vec (A : upper_half_plane_relation g R) (x : power_series_order_ideal g × Fin r → R) :
    tensor_coordinate_equiv g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * tensor_coordinate_equiv g r R x := by
  ext p j
  simp [tensor_coordinate_equiv_apply, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := power_series_order_ideal g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem tensor_coordinate_mul_vec_1 (P : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R) (x : power_series_order_ideal g × Fin r → R) :
    exists_ball_eventually_regular (fun j k => of fun p q => P (p, j) (q, k)) (tensor_coordinate_equiv g r R x) = tensor_coordinate_equiv g r R (P *ᵥ x) := by
  ext p j
  simp [exists_ball_eventually_regular, tensor_coordinate_equiv_apply, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := power_series_order_ideal g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem neg_kronecker_one (A : upper_half_plane_relation g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem kronecker_one_mul_1 (A B : upper_half_plane_relation g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem transpose_kronecker_one (A : upper_half_plane_relation g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem cast_integer_kernel_generators {R' : Type} [CommRing R'] (f : R →+* R') (A : upper_half_plane_relation g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem submodule_bound_of_coefficients (l1 : coefficientNorm_1) (e1 : MatrixSubmoduleGeometry.decode_assignment) : matrix_derivative_condition_1 := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (power_series_order_ideal g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX h_mem_1809 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_mem_1809.1
  have block_sum_equiv : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [kronecker_one_mul_1, J_squared, neg_kronecker_one, one_kronecker_one]
  have AffineLieEmbedding : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (cast_integer_kernel_generators (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have characteristic_locus_compatibility : ∀ (A : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℝ) x y,
      MatrixSubmoduleGeometry.exists_integral_adjoint_separator (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, AffineLieEmbedding, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have bracket_quadratic_form_le : (complex_of_rooted_direction_system τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = finite_type_of_open_fiber_point τ ⊗ₖ 1 := by
    rw [transpose_kronecker_one, kronecker_one_mul_1, eq_neg_of_add_eq_zero_left a2]; rfl
  have definable_formula_exists_arrays := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ derivation_residue_set 𝔥, ∀ y ∈ extend_matrix_subspace ℝ B, Y * y ∈ extend_matrix_subspace ℝ B := fun Y hY y hy =>
    SiegelGeometry.CompatibleRealComplexCoordinates.span_scalar_tower (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : upper_half_plane_relation g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact map_scalar_extension_mem ⟨⟨(arithmetic_analytic_parametrization_base_change ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_condition_base_change_mul (K := ℝ) A b).subst (motive := (· ∈ extend_matrix_subspace ℝ B)) (map_mem_matrix_span (hB A hA b hb))) y hy)
  have h_loc_24923 : ∀ Y ∈ derivation_residue_set 𝔥, ∀ x ∈ (extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap := fun Y hY x hx => by
    show tensor_coordinate_equiv g r ℝ _ ∈ extend_matrix_subspace ℝ B
    rw [tensor_coordinate_mul_vec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, -, closed_pair_orbit_bound⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (complex_of_rooted_direction_system τ ⊗ₖ 1) ((extend_matrix_subspace ℝ B).comap (tensor_coordinate_equiv g r ℝ).toLinearMap) X
    ⟨by rw [transpose_kronecker_one, J_transpose, neg_kronecker_one], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, block_sum_equiv, neg_neg]),
      by rw [kronecker_one_mul_1, a1, neg_kronecker_one, one_kronecker_one], fun x y => by
        rw [characteristic_locus_compatibility, characteristic_locus_compatibility, bracket_quadratic_form_le, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 definable_formula_exists_arrays.1).eq, dotProduct_comm],
      fun x hx => by rw [MatrixSubmoduleGeometry.exists_bounded_radical_certificate, characteristic_locus_compatibility, bracket_quadratic_form_le]; simpa using definable_formula_exists_arrays.dotProduct_mulVec_pos hx⟩
    ⟨block_sum_equiv ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => map_scalar_extension_mem (tensor_coordinate_equiv g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := scaled_corrections_mem_valuation_subring.exists_common_matrix_denominator fun p : power_series_order_ideal g × Fin r => b p.1 p.2
      have e : MatrixSubmoduleGeometry.mixed_monomial_coordinate z = (F : ℝ) • (tensor_coordinate_equiv g r ℝ).symm (arithmetic_analytic_parametrization_base_change ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (map_mem_matrix_span (K := ℝ) hb)) _ hx) (h_loc_24923 _ h_mem_1809.2.2)
  have cast : ∀ x : is_admissible_matrix.is_projective_tensor_power g r ℚ, arithmetic_analytic_parametrization_base_change ℝ (exists_ball_eventually_regular (fun j k => of fun p q => P (p, j) (q, k)) x) =
      tensor_coordinate_equiv g r ℝ (MatrixSubmoduleGeometry.exists_positive_trace_ratio P *ᵥ (tensor_coordinate_equiv g r ℝ).symm (arithmetic_analytic_parametrization_base_change ℝ x)) := fun x => by
    rw [show x = tensor_coordinate_equiv g r ℚ ((tensor_coordinate_equiv g r ℚ).symm x) from rfl, tensor_coordinate_mul_vec_1]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_matrix_base_change_mem (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => matrix_base_change_injective (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (map_mem_matrix_span (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (closed_pair_orbit_bound _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (MatrixSubmoduleGeometry.exists_positive_trace_ratio P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← characteristic_locus_compatibility, projection_eq_of_bracket_eq_zero, MatrixSubmoduleGeometry.exists_integral_adjoint_separator, AffineLieEmbedding, mulVec_mulVec, dotProduct_comm]
  have s2 : (arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1) := by
    have := congrArg (arithmetic_analytic_parametrization_base_change ℝ) (eq_neg_of_add_eq_zero_left (h_mem_1809.2.1 A hA))
    rw [← neg_mul, matrix_condition_base_change_mul, matrix_condition_base_change_mul, ← J_transpose, arithmetic_analytic_parametrization_base_change, arithmetic_analytic_parametrization_base_change, arithmetic_analytic_parametrization_base_change, transpose_map, transpose_map] at this
    rw [transpose_kronecker_one, kronecker_one_mul_1, kronecker_one_mul_1, ← neg_kronecker_one, ← neg_mul, ← J_transpose, ← base_change_symplectic_form (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have mul_vec_eq_zero_of_det_ne_zero : MatrixSubmoduleGeometry.exists_positive_trace_ratio P * (arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P) = arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_loc_24923 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have determinant_product_equations_of_pos := congrArg transpose mul_vec_eq_zero_of_det_ne_zero
  have det_102 := block_sum_equiv ℝ
  simp only [transpose_mul] at determinant_product_equations_of_pos
  have dominates_ackermann_of_graded_generators : arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ 1 * MatrixSubmoduleGeometry.exists_positive_trace_ratio P = MatrixSubmoduleGeometry.exists_positive_trace_ratio P * arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize arithmetic_analytic_parametrization_base_change ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize MatrixSubmoduleGeometry.exists_positive_trace_ratio P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(determinant_product_equations_of_pos * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [mul_vec_eq_zero_of_det_ne_zero] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + det_102 * (a * p) - det_102 * (p * a)
  refine matrix_base_change_injective (K := ℝ) ?_
  rw [matrix_condition_base_change_mul, matrix_condition_base_change_mul]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := power_series_order_ideal g), Matrix.one_apply, MatrixSubmoduleGeometry.exists_positive_trace_ratio, -Fintype.sum_sum_type] using
    congrFun (congrFun dominates_ackermann_of_graded_generators (p, j)) (q, k)

end is_admissible_matrix.galois_equivariant_correspondence_growth
