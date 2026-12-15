import P.RecursiveDegreeEstimate_M16624
import P.ComputablePolynomialDegreeEstimate_M90615

namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

namespace computability_condition_18

theorem computable_id_1 : Computable fun n : ℕ => n :=
  Computable.id

theorem computable_nat_add_3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem com_126 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem com_103 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_nat_div_1 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_polynomial_part_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrec_pow.to_comp.comp hf hg

theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have exists_square_parameter_configuration : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 exists_square_parameter_configuration).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_factorial_1 {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  primrec_factorial_1.to_comp.comp hf

end computability_condition_18

open computability_condition_18 in
theorem computability_condition_holds_6 : computability_condition_18 := by
  intro B hB
  have hD := computable_polynomial_degree_bound_2 3
  have hK := computable_complexity_bound 3
  simp only [recursive_degree_estimate, computable_iteration_bound_1, matrix_degree_bound_1, polynomial_complexity_bound_of_functions, combined_polynomial_complexity_bound, theta_table_size, six_mul_shifted_parameter_product, marked_ideal_order, lifting_degree_bound, arithmetic_growth_bound,
    number_field_size_bound_1, arithmetic_degree_bound_4, polynomial_index_count, geometric_stage_bound, arithmetic_growth_bound_1, translated_modular_norm.cross_ratios_in_subfield, computable_bound_transform, degree_bound_of_function, E.constantH_1, E.constantC_1, ConstantTuple_1.constantSizeC_1]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computable_id_1
    | apply computable_factorial_1
    | apply computable_nat_add_3
    | apply com_126
    | apply com_103
    | apply computable_nat_div_1
    | apply computable_polynomial_part_pow
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
