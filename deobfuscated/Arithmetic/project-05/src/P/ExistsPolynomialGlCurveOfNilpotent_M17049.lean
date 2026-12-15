module

public import P.TopDifferentialForm_M06618

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

namespace number_field_polynomial_solution_condition

def exists_polynomial_gl_curve_of_nilpotent (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem differential_form_eq_sum_monomials (g : ℤ[X]) :
    top_differential_form g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (exists_polynomial_gl_curve_of_nilpotent g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold top_differential_form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [exists_polynomial_gl_curve_of_nilpotent]
    · simp [exists_polynomial_gl_curve_of_nilpotent]
      omega
  · exact mul_one _

theorem lift_differential_sum_eq (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (top_differential_form g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (top_differential_form g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [differential_form_eq_sum_monomials, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : exists_polynomial_gl_curve_of_nilpotent g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [exists_polynomial_gl_curve_of_nilpotent] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem log_height_int_cast (z : ℤ) : w_arith.translated_modular_norm.lie_hom_of_commutator ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold w_arith.translated_modular_norm.lie_hom_of_commutator
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end number_field_polynomial_solution_condition

open number_field_polynomial_solution_condition in
theorem polynomial_solution_spec : number_field_polynomial_solution_condition := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases lift_differential_sum_eq g c with h | h <;> rw [h, log_height_int_cast]
  · simpa using h0
  · exact hB _

end w_arith.FinitePolynomialEstimates
