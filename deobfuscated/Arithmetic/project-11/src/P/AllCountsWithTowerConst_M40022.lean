import P.ModelLiftingPrinciples_M45403
import P.CountsFiveExponentialsOfBound_M76920
import P.ExistsBoundedCounterexampleCondition_M40515

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100

theorem computable_five_exponentials_constant : Computable₂ fiveExponentialsConstant_1 :=
  ((primrec_tower_1 5).comp (Primrec.nat_mul.comp
    (four_term_bounds.primrec_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (four_term_bounds.primrec_pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (four_term_bounds.primrec_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem all_counts_with_tower_const (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) :
    CountingFieldsBounds_1.AllCountsWith_1 towerConst_1 :=
  all_counts_of_field_condition ArithmeticPolynomials.bombieri_lang_height_conjecture_holds witt_transform_of_linear_independent

theorem counts_five_exponentials (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) : CountsFiveExponentials_1 :=
  five_exponentials_of_field_condition (bound_index ArithmeticPolynomials.bombieri_lang_height_conjecture_holds) model_lifting_principles_1 witt_transform_of_linear_independent

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
