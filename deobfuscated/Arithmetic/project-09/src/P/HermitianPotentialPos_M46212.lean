import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.HermitianPositivity

theorem hermitian_potential_smul_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : Space_1 k) :
    exists_hermitian_quadratic_potential H (a • V) = ‖a‖ ^ 2 * exists_hermitian_quadratic_potential H V := by
  simp only [exists_hermitian_quadratic_potential, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem quadratic_form_hermitian_part {k : ℕ} (c : Fin k → Fin k → ℂ) (V : Space_1 k) :
    exists_hermitian_quadratic_potential (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = exists_hermitian_quadratic_potential (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [exists_hermitian_quadratic_potential, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem hermitian_potential_pos {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : Space_1 k} (hV : V ≠ 0) :
    0 < exists_hermitian_quadratic_potential H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem hermitian_form_eq_real_value {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space_1 k) :
    star V ⬝ᵥ H *ᵥ V = (exists_hermitian_quadratic_potential H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [exists_hermitian_quadratic_potential]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem hermitian_dot_eq_quadratic_form {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space_1 k) :
    star (H *ᵥ V) ⬝ᵥ V = (exists_hermitian_quadratic_potential H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, hermitian_form_eq_real_value hH]

theorem inverse_quadratic_form_mul_vec {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : Space_1 k) :
    exists_hermitian_quadratic_potential H⁻¹ (H *ᵥ V) = exists_hermitian_quadratic_potential H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold exists_hermitian_quadratic_potential
  rw [this, hermitian_dot_eq_quadratic_form hH.isHermitian, Complex.ofReal_re]
  rfl

theorem hermitian_cauchy_schwarz {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : Space_1 k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ exists_hermitian_quadratic_potential H V * exists_hermitian_quadratic_potential H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have h_loc_23133 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, h_loc_23133.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : exists_hermitian_quadratic_potential H μ = exists_hermitian_quadratic_potential H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold exists_hermitian_quadratic_potential; rw [this, star_mulVec, h_loc_23133.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, hermitian_form_eq_real_value hH.isHermitian, hermitian_form_eq_real_value hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem norm_sq_eq_star_dot_product {N : ℕ} (w : Space_1 N) : (exists_bounded_radical_certificate w : ℂ) = star w ⬝ᵥ w := by
  simp only [exists_bounded_radical_certificate, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem norm_sq_smul_1 {N : ℕ} (a : ℂ) (w : Space_1 N) : exists_bounded_radical_certificate (a • w) = ‖a‖ ^ 2 * exists_bounded_radical_certificate w := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem fiber_pairing_scaling_identity {N : ℕ} {x : Space_1 N} (hx : x ≠ 0) (V : Space_1 N) (a : ℂ) :
    exists_bounded_radical_certificate (a • (V - ((star x ⬝ᵥ V) / (exists_bounded_radical_certificate x : ℂ)) • x)) = exists_bounded_radical_certificate (a • x) * measurable_fiber_integral_sum x V := by
  have hnx : 0 < exists_bounded_radical_certificate x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [norm_sq_smul_1, norm_sq_smul_1, measurable_fiber_integral_sum]
  have hsub : exists_bounded_radical_certificate (V - ((star x ⬝ᵥ V) / (exists_bounded_radical_certificate x : ℂ)) • x) = exists_bounded_radical_certificate V - ‖star x ⬝ᵥ V‖ ^ 2 / exists_bounded_radical_certificate x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (exists_bounded_radical_certificate x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [norm_sq_eq_star_dot_product]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← norm_sq_eq_star_dot_product]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem fiber_pairing_zero_in_dimension_one (y V : Space_1 1) : measurable_fiber_integral_sum y V = 0 := by
  simp [measurable_fiber_integral_sum, exists_bounded_radical_certificate, dotProduct, mul_pow]

end w_arith.Hyperbolic_1.HermitianPositivity
