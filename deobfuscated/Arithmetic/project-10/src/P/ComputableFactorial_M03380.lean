module
public import P.SharpAbcAtReciprocal_M66698
public import P.ComputableConstNat_M19983

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.FactorialBounds

section Calculus
variable {α : Type} [Primcodable α]

theorem comp_eq_self_of_mem : Computable fun a : ℕ => a := Computable.id

theorem computable_factorial_3 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    coeff_mul_sub_extremes_mem (add_residue_representatives (Computable.fst.comp Computable.snd) (computable_const_nat 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (computable_const_nat 1) step.to₂).of_eq fun _ => key _

theorem computable_iterate {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computable_partial_sum {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    add_residue_representatives (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (add_residue_representatives comp_eq_self_of_mem (computable_const_nat 1)) (computable_const_nat 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computable_recursive_degree_bound_1 {G : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ intertwining_operator_comparison) :
    Computable₂ (recursive_bound_with_fourfold_iterate G intertwining_operator_comparison) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => intertwining_operator_comparison (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      recursive_bound_with_fourfold_iterate G intertwining_operator_comparison j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [recursive_bound_with_fourfold_iterate, e']
      exact congrArg (fun x => intertwining_operator_comparison (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (add_residue_representatives hy (computable_const_nat 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computable_iterate hG (coeff_mul_sub_extremes_mem (computable_const_nat 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => intertwining_operator_comparison (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    add_residue_representatives (add_residue_representatives (ht.comp hβ (coeff_mul_sub_extremes_mem (computable_const_nat 2) hq)) (coeff_mul_sub_extremes_mem (computable_const_nat 4) hq)) (coeff_mul_sub_extremes_mem (computable_const_nat 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computable_iterate hG (coeff_mul_sub_extremes_mem (computable_const_nat 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    intertwining_operator_comparison (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem computable_field_bounds : Computable number_field_integrality_bound ∧ Computable log_height_coord_le_of_first_eq_one.twice_square_add_three_mul ∧
    Computable polynomial_relation_condition_1.integral_extension_bound_5 ∧ Computable integrality_bound ∧ Computable IntegralExtension_6.integral_extension_bound ∧
    Computable GeneratedField.adjoin_degree_square_add_bound ∧ Computable IntermediateFieldAdjunction.matrix_norm_scale ∧
    Computable IntegralSubfields.integral_degree_bound ∧ Computable valuation_exponent_bound ∧ Computable field_extension_bound ∧ Computable diagonal_growth_bound_2 := by
  delta number_field_integrality_bound log_height_coord_le_of_first_eq_one.twice_square_add_three_mul polynomial_relation_condition_1.integral_extension_bound_5 polynomial_relation_condition_1.valuation_complexity_bound_1 polynomial_relation_condition_1.embedding_bound
    polynomial_relation_condition_1.monic_completion_degree_bound polynomial_relation_condition_1.extension_degree_bound_3 integrality_bound IntegralExtension_6.integral_extension_bound GeneratedField.adjoin_degree_square_add_bound
    GeneratedField.augmented_adjoin_degree_bound GeneratedField.adjoin_generator_bound_add_self GeneratedField.adjoin_generator_bound
    GeneratedField.adjoin_bound IntermediateFieldAdjunction.matrix_norm_scale IntermediateFieldAdjunction.doubled_adjoin_degree_budget
    IntermediateFieldAdjunction.adjoin_degree_bound IntegralSubfields.integral_degree_bound IntegralSubfields.integral_degree_bound_4 IntegralSubfields.integral_height_bound_3 IntegralSubfields.integral_coordinate_budget
    IntegralSubfields.integral_coordinate_bound_1 valuation_exponent_bound diagonal_growth_bound_2 field_extension_bound finite_dimension_bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact comp_eq_self_of_mem
    | with_reducible exact computable_const_nat _
    | with_reducible apply add_residue_representatives
    | with_reducible apply coeff_mul_sub_extremes_mem
    | with_reducible apply cartier_operator_pow_sub_pow
    | with_reducible apply computable_factorial_3

theorem computable_elimination_degree_bound_1 : Computable cubic_place_bound := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := computable_field_bounds
  have field : Computable (IntegralExtension_6.integral_extension_bound_4 integrality_bound) := add_residue_representatives ((computable_partial_sum hP).comp hI) hI
  have values : Computable logarithmic_cutoff := hF.comp (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) comp_eq_self_of_mem) (computable_const_nat 1)) hS)
  have u₁ : Computable fun b => logarithmic_cutoff b + 2 * b + 2 := add_residue_representatives (add_residue_representatives values (coeff_mul_sub_extremes_mem (computable_const_nat 2) comp_eq_self_of_mem)) (computable_const_nat 2)
  have finite_index_system_data := add_residue_representatives (hF.comp u₁) u₁
  have family : Computable (RangeBounds.growth_composition_bound IntegralSubfields.integral_degree_bound logarithmic_cutoff) := add_residue_representatives (hF.comp finite_index_system_data) finite_index_system_data
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (coeff_mul_sub_extremes_mem comp_eq_self_of_mem comp_eq_self_of_mem) comp_eq_self_of_mem)
  have v₁ := add_residue_representatives (add_residue_representatives comp_eq_self_of_mem v₀) (coeff_mul_sub_extremes_mem comp_eq_self_of_mem v₀)
  have v₂ := add_residue_representatives (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := add_residue_representatives comp_eq_self_of_mem (computable_const_nat 1)
  have rep : Computable (nested_growth_majorant IntermediateFieldAdjunction.matrix_norm_scale) :=
    coeff_mul_sub_extremes_mem v₃ (coeff_mul_sub_extremes_mem v₃ (add_residue_representatives v₂ (coeff_mul_sub_extremes_mem comp_eq_self_of_mem (hC.comp v₂))))
  have parts : Computable (combined_coordinate_bound (IntegralExtension_6.integral_extension_bound_4 integrality_bound) GeneratedField.adjoin_degree_square_add_bound
      IntermediateFieldAdjunction.matrix_norm_scale) := add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives field hE) rep) values) family
  delta cubic_place_bound
  generalize combined_coordinate_bound (IntegralExtension_6.integral_extension_bound_4 integrality_bound) GeneratedField.adjoin_degree_square_add_bound
    IntermediateFieldAdjunction.matrix_norm_scale = G at parts ⊢
  have step : Computable (growth_bound G) := add_residue_representatives comp_eq_self_of_mem parts
  exact add_residue_representatives (step.comp (add_residue_representatives (step.comp (step.comp (step.comp step))) hN)) (computable_factorial_3 (add_residue_representatives parts comp_eq_self_of_mem))

theorem computable_abc_bound {exists_integral_lift_of_integer : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hk : Computable exists_integral_lift_of_integer) (ht : Computable₂ intertwining_operator_comparison) :
    Computable₂ (arithmetic_comparison_bound exists_integral_lift_of_integer intertwining_operator_comparison) := by
  obtain ⟨int_109, hH, hD, -, -, -, -, -, -, -, hF⟩ := computable_field_bounds
  have hG : Computable (symplectic_reduction_bound polynomial_relation_condition_1.integral_extension_bound_5 log_height_coord_le_of_first_eq_one.twice_square_add_three_mul cubic_place_bound
      fun b => exists_integral_lift_of_integer (diagonal_growth_bound_2 b)) :=
    computable_partial_sum (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives hD int_109) hH) computable_elimination_degree_bound_1) (hk.comp hF))
      (coeff_mul_sub_extremes_mem (computable_const_nat 100) (cartier_operator_pow_sub_pow (add_residue_representatives comp_eq_self_of_mem (computable_const_nat 1)) (computable_const_nat 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => diagonal_growth_bound_2 p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * comparison_size_bound diagonal_growth_bound_2 intertwining_operator_comparison b m :=
    Computable₂.mk (coeff_mul_sub_extremes_mem (computable_const_nat 2) (coeff_mul_sub_extremes_mem (add_residue_representatives (ht.comp hF₁ Computable.snd) (computable_const_nat 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    add_residue_representatives (add_residue_representatives Computable.fst (coeff_mul_sub_extremes_mem (computable_const_nat 2) Computable.snd)) (computable_const_nat 5)
  exact Computable₂.mk ((computable_recursive_degree_bound_1 hG hT).comp Computable.fst hb)

theorem abc_computable_of_computable_bounds {exists_integral_lift_of_integer : ℕ → ℕ} {intertwining_operator_comparison : ℕ → ℕ → ℕ} (hV : effective_height_condition_1 exists_integral_lift_of_integer intertwining_operator_comparison) (hk : Computable exists_integral_lift_of_integer)
    (ht : Computable₂ intertwining_operator_comparison) : AbcStatement_1.field_abc_bound :=
  ⟨arithmetic_comparison_bound exists_integral_lift_of_integer intertwining_operator_comparison, computable_abc_bound hk ht, sharp_abc_at_reciprocal hV⟩

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
