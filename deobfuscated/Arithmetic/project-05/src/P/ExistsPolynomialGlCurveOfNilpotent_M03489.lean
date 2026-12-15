module

public import P.BivariateLift_M08967

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

namespace homogenization_coeff_bound

variable {F : Type} [Field F]

def exists_polynomial_gl_curve_of_nilpotent (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem homogenization_monomial_expansion (g : (𝓞 F)[X]) :
    bivariate_lift g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (exists_polynomial_gl_curve_of_nilpotent g.natDegree i) (g.coeff i) := by
  unfold bivariate_lift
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

theorem lift_differential_sum_eq (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (bivariate_lift g).coeff c = 0 ∨ (bivariate_lift g).coeff c = g.coeff (c 0) := by
  rw [homogenization_monomial_expansion, MvPolynomial.coeff_sum]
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

theorem lie_hom_map_zero [NumberField F] : w_arith.translated_modular_norm.lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [w_arith.translated_modular_norm.lie_hom_of_commutator, h]

end homogenization_coeff_bound

open homogenization_coeff_bound in
theorem homogenization_coeff_bound_1 : homogenization_coeff_bound := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases lift_differential_sum_eq g c with h | h <;> rw [h]
  · rw [lie_hom_map_zero]
    exact h0
  · exact hB _

end w_arith.FinitePolynomialEstimates
