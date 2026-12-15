import P.PadicComplexValuation_M31693
import P.MatrixBoundsOfEntrywiseApprox_M53993

set_option autoImplicit false
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialMatrixSpaces

theorem polynomial_relation_of_integral : analytic_regularity_1 := fun a _ _ _ P p hA hD => (integral_family_over_fraction_field a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.PolynomialMatrixSpaces
