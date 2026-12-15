import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.ContDiffAtSmulFderivApply_M91081
import P.PowMulMemOfSpanMulLe_M14676
import P.InterField_ENNReal_M88872
import P.PowMulMemOfSpanMulLe_M12018
set_option autoImplicit false
open E291425 PolynomialExtensions_1 WeierstrassCoordinates_1 IntegralPolynomials.EffectiveForm_1
open MvPolynomial (aeval)
open ArithmeticPolynomials_5.B.Z (bounded_mv_polynomial_mono variable_degree_and_coeff_sum_le bounded_constant exi_122 evr_100 bounded_sub_of_same_bound matrix_bound_mul_1 eventually_common_zero_condition exceptional_mono_genus)
open WeierstrassCoordinates_1.WeierstrassPolynomial (ScaledLaurentMonomialData)
open scoped Classical
noncomputable section

namespace FieldCoordinates_2.PolynomialSubmodules_1
attribute [local irreducible] ArithmeticPolynomials_5.T
section
end

section
end

section
section
end
end
theorem sum_sq_norm_inner_matrix_mul_vec_eq {g : ℕ} {a : Alg_100} : NormalizedWeightCoordinates g a ↔ PolynomialExpressionBound (Empty.elim : Empty → Alg_100) g a :=
  ⟨fun h => ⟨Nat.zero_le _, eventually_common_zero_condition (f := fun _ : Unit => none) (fun _ _ _ => rfl) h le_rfl⟩, fun h => eventually_common_zero_condition (f := fun _ : Option Empty => ())
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl) ((congrArg (Exceptional_1 g) (funext (by rintro (_ | ⟨⟨⟩⟩); rfl))).mp h.2) le_rfl⟩

section
end

end FieldCoordinates_2.PolynomialSubmodules_1
