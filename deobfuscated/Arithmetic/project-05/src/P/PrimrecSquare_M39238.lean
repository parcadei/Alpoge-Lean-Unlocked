module
public import P.DedekindIdealOfUniformBounds_M20550

@[expose] public section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

namespace primitive_recursive_encoding

theorem primrec_square : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem primrec_polynomial_degree_bound_1 :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_square)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_square primrec_square) primrec_square) Primrec.id))
    primrec_square

end primitive_recursive_encoding

open primitive_recursive_encoding in
theorem encoding_primrec : primitive_recursive_encoding :=
  Primrec.of_eq primrec_polynomial_degree_bound_1 fun d => by unfold primitive_recursive_degree_bound; ring

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
