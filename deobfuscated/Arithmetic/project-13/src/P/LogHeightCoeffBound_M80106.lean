import P.NumberFieldExtensionCondition_M89927
import P.LogHeightLeSumLogHeight_M19430

section

namespace w_arith.V.Bounded_1.ExplicitInequalities_1

open AbcStatement_1 NumberField Height Module w_arith.V.EffectiveForm_1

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
  refine (w_arith.V.Bounded_1.number_field_extension_condition_holds_17 F _ bounded_field_representation_one).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) =>
      logHeight₁ (p.coeff e / p.leadingCoeff))

end number_field_extension_condition_47

end w_arith.V.Bounded_1.ExplicitInequalities_1
