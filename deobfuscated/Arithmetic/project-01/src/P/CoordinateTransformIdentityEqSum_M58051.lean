import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CoordinateMatrixTransform_M04318

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3

namespace w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ComplexMatrixMeasure

open w_arith.Hyperbolic_1

variable {N R n : ℕ}

private theorem star_dot_self_eq_1 (v : Space_1 N) : star v ⬝ᵥ v = (exists_bounded_radical_certificate v : ℂ) := by
  simp only [dotProduct, exists_bounded_radical_certificate, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem coordinate_transform_quadratic_form (s : Fin R → Space_1 N) (c : Matrix (Fin R) (Fin R) ℂ) (η : Space_1 N) :
    star η ⬝ᵥ coordinate_matrix_transform s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [coordinate_matrix_transform, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem norm_sq_eq_re_star_dot (w : Space_1 n) : exists_bounded_radical_certificate w = (star w ⬝ᵥ w).re := by
  rw [star_dot_self_eq_1, Complex.ofReal_re]

private theorem potential_one (w : Space_1 n) : exists_hermitian_quadratic_potential (1 : Matrix (Fin n) (Fin n) ℂ) w = exists_bounded_radical_certificate w := by
  rw [exists_hermitian_quadratic_potential, one_mulVec, norm_sq_eq_re_star_dot]

private theorem is_hermitian_coordinate_transform (s : Fin R → Space_1 N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (coordinate_matrix_transform s c).IsHermitian := by
  unfold coordinate_matrix_transform IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem complex_coordinate_matrix_is_hermitian (y : Space_1 N) : (complex_coordinate_matrix y).IsHermitian := by
  unfold complex_coordinate_matrix IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem hermitian_dot_eq_quadratic_form {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : Space_1 N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem hermitian_eq_zero_of_quadratic_zero {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : Space_1 N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have twisted_real_part_cosine_bound : ∀ u v : Space_1 N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [hermitian_dot_eq_quadratic_form hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have szp_100 : ∀ u v : Space_1 N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := twisted_real_part_cosine_bound u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (twisted_real_part_cosine_bound u v) ?_
    simpa using h2
  ext i j
  have h3 := szp_100 (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem coordinate_matrix_pairing_eq_zero {y : Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (v : Space_1 N) :
    star y ⬝ᵥ complex_coordinate_matrix y *ᵥ v = 0 := by
  rw [complex_coordinate_matrix, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    star_dot_self_eq_1, hy]
  simp

private theorem transformed_quadratic_form (y : Space_1 N) (D : Matrix (Fin N) (Fin N) ℂ) (v : Space_1 N) :
    star v ⬝ᵥ (complex_coordinate_matrix y * D * complex_coordinate_matrix y) *ᵥ v = star (complex_coordinate_matrix y *ᵥ v) ⬝ᵥ D *ᵥ (complex_coordinate_matrix y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (complex_coordinate_matrix_is_hermitian y).eq]

private theorem hermitian_potential_coordinates {c : Matrix (Fin R) (Fin R) ℂ} {y : Space_1 N} {s : Fin R → Space_1 N}
    {b : Fin n → Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space_1 N, ξ ⬝ᵥ y = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ b j) = exists_hermitian_quadratic_potential c fun i => ξ ⬝ᵥ s i) :
    complex_coordinate_matrix y * (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c) * complex_coordinate_matrix y = 0 := by
  refine hermitian_eq_zero_of_quadratic_zero ?_ fun v => ?_
  · have hD : (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c).IsHermitian :=
      (is_hermitian_coordinate_transform b isHermitian_one).sub (is_hermitian_coordinate_transform s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (complex_coordinate_matrix_is_hermitian y).eq, hD.eq, Matrix.mul_assoc]
  · rw [transformed_quadratic_form]
    set η := complex_coordinate_matrix y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, coordinate_matrix_pairing_eq_zero hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, coordinate_transform_quadratic_form, coordinate_transform_quadratic_form]
    rw [norm_sq_eq_re_star_dot] at h
    simp only [exists_hermitian_quadratic_potential, one_mulVec] at h ⊢
    linarith

private theorem coordinate_transform_identity_eq_sum (b : Fin n → Space_1 N) :
    coordinate_matrix_transform b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [coordinate_matrix_transform, one_apply, ite_smul]

private theorem mul_projection_of_kernel {H : Matrix (Fin N) (Fin N) ℂ} {y : Space_1 N} (h_mem_1209 : H *ᵥ y = 0) :
    H * complex_coordinate_matrix y = H := by
  rw [complex_coordinate_matrix, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, h_mem_1209]
  simp

private theorem projection_mul_of_hermitian_kernel {H : Matrix (Fin N) (Fin N) ℂ} {y : Space_1 N} (hH : H.IsHermitian)
    (h_mem_1209 : H *ᵥ y = 0) : complex_coordinate_matrix y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, h_mem_1209, star_zero]
  rw [complex_coordinate_matrix, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem projection_mul_vector (y v : Space_1 N) : complex_coordinate_matrix y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [complex_coordinate_matrix, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem hermitian_kernel_criterion {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space_1 N} {s : Fin R → Space_1 N} {b : Fin n → Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (hH : H.IsHermitian)
    (h_mem_1209 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space_1 N, ξ ⬝ᵥ y = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ b j) = exists_hermitian_quadratic_potential c fun i => ξ ⬝ᵥ s i) :
    ∑ j, exists_hermitian_quadratic_potential H (b j) = (H * coordinate_matrix_transform s c).trace.re := by
  have hsum : ∑ j, exists_hermitian_quadratic_potential H (b j) = (H * coordinate_matrix_transform b 1).trace.re := by
    rw [coordinate_transform_identity_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exists_hermitian_quadratic_potential, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have house_zero_2 := hermitian_potential_coordinates hy hc hb
  have trace_bound_of_entry_bounds : (H * (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c)).trace = 0 := by
    calc (H * (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c)).trace
        = (complex_coordinate_matrix y * (H * complex_coordinate_matrix y * (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c))).trace := by
          rw [mul_projection_of_kernel h_mem_1209, ← Matrix.mul_assoc, projection_mul_of_hermitian_kernel hH h_mem_1209]
      _ = (H * (complex_coordinate_matrix y * (coordinate_matrix_transform b 1 - coordinate_matrix_transform s c) * complex_coordinate_matrix y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [house_zero_2, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at trace_bound_of_entry_bounds
  rw [trace_bound_of_entry_bounds]

private theorem cons_inner_product_formula (hG : PrimeFamilyEstimates) {y : Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (b : Fin n → Space_1 N) :
    sum_100 (Fin.cons y b : Fin (n + 1) → Space_1 N) = sum_100 (N := N) fun j => complex_coordinate_matrix y *ᵥ b j := by
  have h_loc_7969 : star y ⬝ᵥ y = 1 := by rw [star_dot_self_eq_1, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have height_bihomogeneous_le : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → Space_1 N) k) =
      Fin.cons y fun j => complex_coordinate_matrix y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, projection_mul_vector, Fin.succ_inj, sub_eq_neg_add]
  have dif_105 : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have eval_weighted_homogeneous_smul_1 := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [height_bihomogeneous_le, dif_105, norm_one, one_pow, one_mul] at eval_weighted_homogeneous_smul_1
  rw [← eval_weighted_homogeneous_smul_1, sum_100, sum_100, det_succ_row_zero, Fin.sum_univ_succ]
  have h_loc_14619 : ∀ j, star y ⬝ᵥ complex_coordinate_matrix y *ᵥ b j = 0 := fun j => coordinate_matrix_pairing_eq_zero hy _
  simp [h_loc_7969, h_loc_14619]
  rfl

private theorem identity_transform_inner_product (hG : PrimeFamilyEstimates) (B : Fin n → Space_1 N) :
    matrix_power_bound n (coordinate_matrix_transform B 1) = sum_100 B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : coordinate_matrix_transform B 1 = A * Aᴴ := by
    rw [coordinate_transform_identity_eq_sum]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have h_loc_8800 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖row_100 B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : row_100 B α = (A.submatrix α id).det := by
      rw [row_100, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h_le_5527 := ((hG N n).1 B).1
  rw [matrix_power_bound, hA]
  simp only [h_loc_8800]
  have h_loc_16538 : (∑ α, ‖row_100 B α‖ ^ 2) = exists_bounded_radical_certificate (row_100 B) := rfl
  rw [h_loc_16538, ← h_le_5527]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem hermitian_orthogonal_bound {N R n : ℕ} (hG : PrimeFamilyEstimates) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space_1 N} {s : Fin R → Space_1 N} {b : Fin n → Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space_1 N, ξ ⬝ᵥ y = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ b j) = exists_hermitian_quadratic_potential c fun i => ξ ⬝ᵥ s i) :
    sum_100 (Fin.cons y b : Fin (n + 1) → Space_1 N) = matrix_power_bound n (complex_coordinate_matrix y * coordinate_matrix_transform s c * complex_coordinate_matrix y) := by
  have house_zero_2 := hermitian_potential_coordinates hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at house_zero_2
  have hP : complex_coordinate_matrix y * coordinate_matrix_transform b 1 * complex_coordinate_matrix y = coordinate_matrix_transform (fun j => complex_coordinate_matrix y *ᵥ b j) 1 := by
    rw [coordinate_transform_identity_eq_sum, coordinate_transform_identity_eq_sum, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have wed_100 : star (b j) ᵥ* complex_coordinate_matrix y = star (complex_coordinate_matrix y *ᵥ b j) := by
      rw [star_mulVec, (complex_coordinate_matrix_is_hermitian y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, wed_100]
  rw [← house_zero_2, hP, identity_transform_inner_product hG, cons_inner_product_formula hG hy]

end w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ComplexMatrixMeasure
