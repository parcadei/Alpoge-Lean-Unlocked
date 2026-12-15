import P.UniformBoundOfPolynomialHeight_M57928
import P.ComputableNatMul_M31781

namespace w_arith.NumberFieldProjectiveHeights

open witt_homogeneous_certificate.polynomial_coefficient_condition_15

theorem computable_number_field_parameter : Computable genus_degree_bound_5 :=
  (computable₂_ack.comp (Computable.const 12)
    (computable_nat_add_3 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computable_polynomial_bound_add : Computable₂ fun g d : ℕ => genus_degree_bound_5 (g + d) :=
  (computable_number_field_parameter.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem computable_polynomial_degree_scale : Computable genus_degree_scaled_bound :=
  (com_126 Computable.id (computable_fiber_sum computable_number_field_parameter)).of_eq fun _ => rfl

theorem computable_polynomial_height_scale : Computable₂ degree_mul_lifted_genus_bound :=
  (com_126 Computable.fst
    ((computable_lift computable_number_field_parameter computable_polynomial_bound_add).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end w_arith.NumberFieldProjectiveHeights
