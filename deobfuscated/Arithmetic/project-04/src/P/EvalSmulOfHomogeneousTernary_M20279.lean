import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CoordinateMatrixTransform_M04318

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3

namespace w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.PolynomialDistribution

open w_arith.Hyperbolic_1

private lemma star_mul_self_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma mul_star_eq_one_of_norm_one {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact star_mul_self_of_norm_eq_one ha

theorem hermitian_potential_smul_2 {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : Space_1 N) :
    exists_hermitian_quadratic_potential H (a • V) = ‖a‖ ^ 2 * exists_hermitian_quadratic_potential H V := by
  unfold exists_hermitian_quadratic_potential
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem coordinate_transform_smul_invariant {N R : ℕ} (s : Fin R → Space_1 N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    coordinate_matrix_transform (fun i => a • s i) c = coordinate_matrix_transform s c := by
  unfold coordinate_matrix_transform
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_star_eq_one_of_norm_one ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem coordinate_matrix_unit_smul {N : ℕ} (y : Space_1 N) {a : ℂ} (ha : ‖a‖ = 1) : complex_coordinate_matrix (a • y) = complex_coordinate_matrix y := by
  unfold complex_coordinate_matrix
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := mul_star_eq_one_of_norm_one ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem eval_smul_of_homogeneous_ternary {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : Space_1 N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma hermitian_form_add_expand (V W : Space_1 N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma hermitian_form_smul_left (a : ℂ) (V W : Space_1 N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma hermitian_form_smul_right (a : ℂ) (V W : Space_1 N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma hermitian_pairing_swap {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : Space_1 N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma hermitian_quadratic_im_eq_zero {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : Space_1 N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := hermitian_pairing_swap hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma sesquilinear_zero_of_quadratic_zero {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : Space_1 N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : Space_1 N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := hermitian_form_add_expand H V W
  have h2 := hermitian_form_add_expand H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, hermitian_form_smul_left, hermitian_form_smul_right] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma entry_eq_single_dot_mul_vec (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : Space_1 N) ⬝ᵥ H *ᵥ (Pi.single j 1 : Space_1 N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem hermitian_eq_of_quadratic_eq {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, exists_hermitian_quadratic_potential H₁ V = exists_hermitian_quadratic_potential H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : Space_1 N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold exists_hermitian_quadratic_potential at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [hermitian_quadratic_im_eq_zero hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [entry_eq_single_dot_mul_vec (H₁ - H₂) i j, sesquilinear_zero_of_quadratic_zero hQ, Matrix.zero_apply]

theorem mul_vec_eq_zero_of_translation {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : Space_1 N}
    (hH : H.IsHermitian) (h : ∀ (V : Space_1 N) (a : ℂ), exists_hermitian_quadratic_potential H (V + a • y) = exists_hermitian_quadratic_potential H V) : H *ᵥ y = 0 := by
  have hy : exists_hermitian_quadratic_potential H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [exists_hermitian_quadratic_potential]
  have key : ∀ (V : Space_1 N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold exists_hermitian_quadratic_potential at e hy
    rw [hermitian_form_add_expand, hermitian_form_smul_left, hermitian_form_smul_right, hermitian_form_smul_left, hermitian_form_smul_right,
      hermitian_pairing_swap hH V y] at e
    simp only [Complex.add_re] at e
    have twisted_real_part_cosine_bound : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : Space_1 N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma star_dot_self_eq_1 {N : ℕ} (y : Space_1 N) : star y ⬝ᵥ y = ((exists_bounded_radical_certificate y : ℝ) : ℂ) := by
  simp only [dotProduct, exists_bounded_radical_certificate, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma coordinate_matrix_mul_vec_self_eq_zero {N : ℕ} {y : Space_1 N} (hy : exists_bounded_radical_certificate y = 1) : complex_coordinate_matrix y *ᵥ y = 0 := by
  unfold complex_coordinate_matrix
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, star_dot_self_eq_1, hy]
  ext l
  simp

private lemma conj_transpose_coordinate_matrix {N : ℕ} (y : Space_1 N) : (complex_coordinate_matrix y)ᴴ = complex_coordinate_matrix y := by
  unfold complex_coordinate_matrix
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma coordinate_transform_eq_matrix_product {N R : ℕ} (s : Fin R → Space_1 N) (c : Matrix (Fin R) (Fin R) ℂ) :
    coordinate_matrix_transform s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [coordinate_matrix_transform, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exists_matrix_of_span_cons {N n R : ℕ} {y : Space_1 N} {s : Fin R → Space_1 N} {V : Fin n → Space_1 N}
    (hy : exists_bounded_radical_certificate y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space_1 N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      complex_coordinate_matrix y * coordinate_matrix_transform s c * complex_coordinate_matrix y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := complex_coordinate_matrix y with h_loc_20177
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [h_loc_20177, coordinate_matrix_mul_vec_self_eq_zero hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have h_loc_14536 : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose h_loc_14536
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h_loc_20177, conj_transpose_coordinate_matrix,
      ← h_loc_20177] at this
  rw [coordinate_transform_eq_matrix_product]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [h_loc_14536, hSP]; simp only [Matrix.mul_assoc]

end w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.PolynomialDistribution
