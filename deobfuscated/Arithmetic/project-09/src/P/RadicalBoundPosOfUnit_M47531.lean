import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.ExistsEmbeddingTensorRetraction_M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.PolynomialMeasure_6

open MultivariatePolynomialMeasure

variable {N R : ℕ}

private theorem quadratic_value_smul_eq_sq_mul (a : ℂ) (y : Space_1 N) : exists_bounded_radical_certificate (a • y) = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
  simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem eval_polynomial_matrix_smul (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space_1 N) :
    eval_polynomial_matrix c (a • y) = eval_polynomial_matrix c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (exists_bounded_radical_certificate (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (exists_bounded_radical_certificate y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', quadratic_value_smul_eq_sq_mul]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [eval_polynomial_matrix, Matrix.of_apply, key]

theorem matrix_eval_star_eq (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space_1 N} (hy : exists_bounded_radical_certificate y = 1) :
    eval_polynomial_matrix c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [eval_polynomial_matrix, hy]

theorem cont_diff_on_eval_polynomial_matrix (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : Space_1 N => fun i j => eval_polynomial_matrix c y i j) {0}ᶜ := by
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : Space_1 N => y p.1 * star (y p.2) / (exists_bounded_radical_certificate y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : Space_1 N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : Space_1 N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (exists_bounded_radical_certificate : Space_1 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : Space_1 N => (exists_bounded_radical_certificate y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (radical_bound_pos_of_unit hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have exi_115 : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : Space_1 N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (exists_bounded_radical_certificate y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (exists_ad_nilpotent_eigenvector_of_row_pairings p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => exi_115 (c i j)

end w_arith.Hyperbolic_1.PolynomialMeasure_6
