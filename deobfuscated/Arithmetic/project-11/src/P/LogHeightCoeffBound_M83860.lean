import P.LogHeightLeSumLogHeight_M20164
import Mathlib.NumberTheory.Height.NumberField

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.bivariate_height_bound.ExplicitInequalities_1

open NumberField Height Module

namespace number_field_extension_condition_47

theorem log_height_coeff_bound {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have aeval_smul_of_homogeneous_2 : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [aeval_smul_of_homogeneous_2, ← logHeight_comp_equiv Fin.revPerm]
  have bounded_field_representation_one : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm)
      0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (FinitePolynomialEvaluation.number_field_zeta_condition.number_field_extension_condition_holds_17 F _ bounded_field_representation_one).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end number_field_extension_condition_47

end ExplicitBounds_1.NumberFieldPolynomials_7.bivariate_height_bound.ExplicitInequalities_1
