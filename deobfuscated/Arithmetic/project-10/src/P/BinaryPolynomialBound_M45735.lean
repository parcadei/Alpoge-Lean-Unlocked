import P.DedekindArithmeticRelation_M23107
import P.HeightSizeCondition_M83636
import P.ComputableFactorial_M03380

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.E.ValuationOperatorBounds w_arith.V.SeparatingFormFamily Loc Loc.RingBifiltration Loc.Sized_1 Loc.PolynomialMatrix_7 IndicatorDecomposition ideal_parameter_bound ideal_parameter_bound.weighted_degree_descent DifferentialExactness AnalyticPolynomial_1

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem computable_log_two (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computable_recursive_degree_bound (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => affine_recursive_degree_bound (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = affine_recursive_degree_bound G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (hg.comp Computable.fst))
      (coeff_mul_sub_extremes_mem (add_residue_representatives (hf.comp Computable.fst) (computable_const_nat 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem computable_auxiliary_functions : Computable (kernel_vector_bound core_size_bound) ∧ Computable₂ (kernel_vector_bound_1 core_size_bound) ∧ Computable genus_degree_bound_1 ∧
    Computable natural_growth_function ∧ Computable (local_height_majorant binary_degree_bound_1) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (binary_form_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (degree_threshold_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (trace_matrix_parameter_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (unary_matrix_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_matrix_bound_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_matrix_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (splitting_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_matrix_size_bound_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_complexity_bound_8.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (list_degree_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (denominator_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (ideal_count_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (number_field_exponent_bound.eq_1 ideal_count_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step (number_field_growth_bound_2.eq_1 ideal_count_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step (genus_polynomial_size_bound.eq_1 recursive_polynomial_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_degree_cutoff_1.eq_1 recursive_polynomial_degree_bound list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_height_cutoff.eq_1 recursive_polynomial_degree_bound (number_field_exponent_bound ideal_count_bound_1) (number_field_growth_bound_2 ideal_count_bound_1) list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step (matrix_card_bound_1.eq_1 recursive_polynomial_degree_bound (number_field_exponent_bound ideal_count_bound_1) (number_field_growth_bound_2 ideal_count_bound_1) list_degree_bound) ?_ fun _ => ?_
  rotate_left
  refine step (auxiliary_degree_cutoff_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_genus_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (kernel_vector_bound.eq_1 core_size_bound) ?_ fun _ => ?_
  rotate_left
  refine step (polynomial_family_degree.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (triple_place_family_bound_lt_tower.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (genus_degree_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (factorial_two_pow_mul_self.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (integer_size_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (integral_degree_bound_1.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (height_margin_bound.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (integral_degree_bound_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (prime_local_pole_data.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (iterated_height_majorant.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step (height_margin_inequality.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step (iterated_height_majorant_bound.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine step (local_height_majorant.eq_1 binary_degree_bound_1) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta kernel_vector_bound_1 polynomial_system_bound polynomial_index_count substitution_degree_bound factorial_add_self recursive_complexity_bound pullback_elimination_degree_bound degree_weight_bound_1 finite_place_index_1 polynomial_degree_bound_7 polynomial_degree_parameter
    try delta natural_growth_function arithmetic_complexity_bound degree_iteration_bound linear_height_polynomial_bound mul_106 period_growth_bound_1 PrimePolynomialFamily.bound rank_power_bound polynomial_degree_majorant
    repeat' first
      | with_reducible assumption
      | with_reducible exact comp_eq_self_of_mem
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact computable_const_nat _
      | with_reducible apply add_residue_representatives
      | with_reducible apply coeff_mul_sub_extremes_mem
      | with_reducible apply cartier_operator_pow_sub_pow
      | with_reducible apply computable_factorial_3
      | with_reducible apply computable_log_two
      | with_reducible apply computable_recursive_degree_bound
      | with_reducible apply computable_iterate computable_pow_mul_pow
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta binary_degree_bound_1 degree_scaled_generator_bound recursive_polynomial_degree_bound core_size_bound

theorem binary_polynomial_bound {size : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ intertwining_operator_comparison) :
    Computable₂ (comparison_size_bound size intertwining_operator_comparison) :=
  Computable₂.mk (coeff_mul_sub_extremes_mem (add_residue_representatives (ht.comp (hs.comp Computable.fst) Computable.snd) (computable_const_nat 1)) (hs.comp Computable.fst))

theorem filtration_comp_comp {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem computable_scaled_size {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (coeff_mul_sub_extremes_mem (add_residue_representatives (hB.comp hs) (computable_const_nat 1)) hs)

end w_arith.exists_symplectic_action_with_shift.four_term_bounds

namespace w_arith.exists_symplectic_action_with_shift
open four_term_bounds

def block_growth : ℕ → ℕ → ℕ := local_height_majorant_1 E.constantZero_1 binary_degree_bound_1 natural_growth_function

theorem sharp_inequality_at_reciprocal_succ (d n : ℕ) : AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (block_growth d n) := computable_local_height_bound dedekind_arithmetic_relation_1 d n

theorem computable_binary_polynomial_bound : Computable₂ block_growth := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := computable_auxiliary_functions
  delta block_growth local_height_majorant_1 height_growth_function global_height_majorant
  exact computable_abc_bound (filtration_comp_comp (filtration_comp_comp (filtration_comp_comp h₀ h₂) h₃) h₄)
    (binary_polynomial_bound h₄ (binary_polynomial_bound h₃ (binary_polynomial_bound h₂ (computable_scaled_size
      (E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.2 E.ConstantFamily_1.comparisonConstantDiagonal_1 E.auxiliaryConstant_1 E.ConstantFamily_1.component_count_le E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.1) h₁))))

theorem abc_computability_condition : AbcStatement_1.field_abc_bound := ⟨block_growth, computable_binary_polynomial_bound, sharp_inequality_at_reciprocal_succ⟩

end w_arith.exists_symplectic_action_with_shift
