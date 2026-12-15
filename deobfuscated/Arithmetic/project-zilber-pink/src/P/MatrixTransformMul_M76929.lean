import P.EigenvalueValuationEqOfIntegralLeftMul_M02963
import P.ComplexMatrixReductionConsequences_M04322

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate GeneratedDegreeBound Std period_endomorphism_algebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem block_mul_vec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (norm_sq_mul_pow_le_sum_of_squares κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem product_pairing_eq_sum (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares κ E) x y = ∑ j, exists_integral_adjoint_separator E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (norm_sq_mul_pow_le_sum_of_squares κ E).map (Int.cast : ℤ → ℝ) = norm_sq_mul_pow_le_sum_of_squares κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [exists_integral_adjoint_separator, this, ← block_mul_vec_apply, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem matrix_transform_sq_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : norm_sq_mul_pow_le_sum_of_squares κ A * norm_sq_mul_pow_le_sum_of_squares κ A = -1 := by
  rw [norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem valuation_div_le_of_mul_bound {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : GeneratedDegreeBound E J) : GeneratedDegreeBound (norm_sq_mul_pow_le_sum_of_squares κ E) (norm_sq_mul_pow_le_sum_of_squares κ J) where
  ad_kernel_stable := by
    rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.ad_kernel_stable)
  exists_universal_support_polynomial := by
    rw [norm_sq_mul_pow_le_sum_of_squares, det_blockDiagonal, Finset.prod_const]
    exact h.exists_universal_support_polynomial.pow _
  sq := matrix_transform_sq_neg_one h.sq
  sym x y := by simp only [product_pairing_eq_sum, block_mul_vec_apply, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [exists_bounded_radical_certificate, product_pairing_eq_sum, block_mul_vec_apply]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, exists_integral_adjoint_separator], (h.pos _ e).le]
theorem standard_matrix_stabilization {E : Matrix ι ι ℤ} (h : Std E) : Std (norm_sq_mul_pow_le_sum_of_squares κ E) := ⟨matrix_transform_sq_neg_one h.1, fun p q => by
  rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem mem_of_mem_extend_matrix_subspace {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ extend_matrix_subspace K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ extend_matrix_subspace K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem map_mem_matrix_span (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ extend_matrix_subspace K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem matrix_transform_mul_1 {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : exists_positive_trace_ratio (x * y) = exists_positive_trace_ratio x * exists_positive_trace_ratio y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem matrix_product_mem_real_extension (exists_affine_fourth_power_repr : exponential_coordinate_list) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)}
    (st : ∀ a ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, complex_of_rooted_direction_system τ * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U := fun w hw =>
  (Submodule.span_le (p := (extend_matrix_subspace ℝ U).comap (mulRightLinearMap _ ℝ (exists_positive_trace_ratio w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change exists_positive_trace_ratio a * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U
    rw [← matrix_transform_mul_1]
    exact map_mem_matrix_span ℝ (st a ha w hw)) ((exists_affine_fourth_power_repr g).2.2.2.2 τ h).1.2.2

theorem frame_submodule_decomposition (f : Frame) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {v} {v₀ v₁ : is_admissible_matrix.is_projective_tensor_power g r ℚ} {U U₁ : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} (m : rational_tensor_subspace_condition τ v v₀ U)
    (st : ∀ a ∈ SiegelGeometry.subobject_of_weighted_submodule τ, ∀ w ∈ U₁, a * w ∈ U₁) (wed_100 : v + exists_positive_trace_ratio v₁ ∈ extend_matrix_subspace ℝ U₁) : U ≤ U₁ := by
  have d := finite_bound_of_coefficient_norm f.coefficient_norm_4 f.absolute_value_compatibility_15 (is_term_conditional_prod f.coefficient_norm_4) g
  let c : is_admissible_matrix.is_projective_tensor_power g r ℝ →ₗ[ℝ] power_series_order_ideal g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |norm_sq_mul_pow_le_sum_of_squares (Fin r) (-complex_of_rooted_direction_system τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, transpose_mul_form_eq_form_mul, -⟩ := (MatrixSubmoduleGeometry.map_bilinear_expression _).choose_spec _ _ ((extend_matrix_subspace ℝ U₁).map c) X (valuation_div_le_of_mul_bound (d.2 τ h).1.cont_diff_and_polynomial_of_linear_generators) (standard_matrix_stabilization d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental (of fun p _ : power_series_order_ideal g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (map_mem_matrix_span ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-complex_of_rooted_direction_system τ * x, ?_, funext fun p => (congrFun (block_mul_vec_apply (-complex_of_rooted_direction_system τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (extend_matrix_subspace ℝ U₁).comap (mulLeftLinearMap _ ℝ (-complex_of_rooted_direction_system τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -complex_of_rooted_direction_system τ * exists_positive_trace_ratio w ∈ extend_matrix_subspace ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (matrix_product_mem_real_extension f.exponential_coordinates h st w hw))
  have k : ∀ x, MatrixSubmoduleGeometry.exists_positive_trace_ratio (1 - P) *ᵥ x = x - MatrixSubmoduleGeometry.exists_positive_trace_ratio P *ᵥ x := fun x => by
    rw [show MatrixSubmoduleGeometry.exists_positive_trace_ratio (1 - P) = 1 - MatrixSubmoduleGeometry.exists_positive_trace_ratio P from (map_sub MatrixSubmoduleGeometry.rational_matrix_to_real_1 _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ period_endomorphism_algebra (norm_sq_mul_pow_le_sum_of_squares (Fin r) (-complex_of_rooted_direction_system τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * MatrixSubmoduleGeometry.exists_positive_trace_ratio P = _ from transpose_mul_form_eq_form_mul]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem wed_100)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (exists_positive_trace_ratio w))
  suffices H : MatrixSubmoduleGeometry.exists_positive_trace_ratio Q *ᵥ c (exists_positive_trace_ratio w) = 0 by
    obtain rfl : y = exists_positive_trace_ratio w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact mem_of_mem_extend_matrix_subspace (K := ℝ) hy
  clear hy e p1 p2 transpose_mul_form_eq_form_mul k hX d f h st wed_100
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [norm_sq_mul_pow_le_sum_of_squares, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, MatrixSubmoduleGeometry.exists_positive_trace_ratio, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem twisted_sum_mem_complex_extension {L : Sub r} {x : IteratedIdealBounds r ℝ} (h : x ∈ extend_matrix_subspace ℝ L) : exists_nonzero_twisted_power_sum x ∈ extend_matrix_subspace ℂ L :=
  (Submodule.span_le (p := ((extend_matrix_subspace ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact map_mem_matrix_span ℂ hy) h

theorem pairing_mem_extend {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, bilinear_operation_bound v w ∈ L) {x} (hx : x ∈ extend_matrix_subspace ℝ U) :
    bilinear_operation_bound (exists_positive_trace_ratio v) x ∈ extend_matrix_subspace ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = exists_positive_trace_ratio (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [exists_positive_trace_ratio, J, one_apply] <;> split_ifs <;> simp
    convert map_mem_matrix_span ℝ (h w hw)
    rw [bilinear_operation_bound, bilinear_operation_bound, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = exists_positive_trace_ratio _ - exists_positive_trace_ratio _
    rw [matrix_transform_mul_1, matrix_transform_mul_1, matrix_transform_mul_1, matrix_transform_mul_1]
    rfl
  | zero => simp [bilinear_operation_bound]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [bilinear_operation_bound, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem trace_ratio_decomposition {s : WittCoordinateLift r} {U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {s₀ L} (m : tensor_submodule_condition_1 s U s₀ L) {s₁ : IteratedIdealBounds r ℚ} {L₁ : Sub r}
    (auxiliary_polynomial_substitution_1 : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, bilinear_operation_bound w w' ∈ L₁) (hs : s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s₁) ∈ extend_matrix_subspace ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (MatrixSubmoduleGeometry.double_annihilator L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := MatrixSubmoduleGeometry.exists_common_denominator_of_transcendental y
  have t : ∀ Y : IteratedIdealBounds r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le _ * Y).trace = _
    rw [MatrixSubmoduleGeometry.determinant_bound_add, add_mul, trace_add, ← trace_transpose (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le zᵀ)ᵀ = MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (auxiliary_polynomial_substitution_1 Y h), hy Y h, mul_zero]
  have c : ∀ Y : IteratedIdealBounds r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * exists_nonzero_twisted_power_sum (exists_positive_trace_ratio Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end is_admissible_matrix.complex_span_of_rational_vectors
