import P.ExistsUniformIntegralSpanBound_M83926
import P.AnalyticAtOfLocalCondition_M64508
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsMonicDivisionDegreeBound_M25418
import P.SumSqNormInnerMatrixMulVecEq_M67266
import P.ValuationBoundOfFourTermRelation_M18263

set_option autoImplicit false
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index NumberFieldPolynomials_5
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : IsHypersurfacePresentation}
theorem intermediate_field_of_polynomial_hypotheses (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem le_pow_of_exponent_le {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (definable_vector_combination : ContainsSpecialLinear_1 R)
include definable_vector_combination
theorem lie_preservation_equations (h : a ≤ PolynomialMatrix_4.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((PolynomialMatrix_4.iterate_le_ackermann_2 (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (NumberFieldPolynomials_5.ad definable_vector_combination (j := 0) le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by omega))) : _ ≤ A 2 R)).trans_eq iterate_bound_succ.symm))
theorem le_add_two_pow : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) _)
theorem skew_adjoint_of_hermitian_contraction (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  le_pow_of_exponent_le (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (NumberFieldPolynomials_5.ad definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)))
theorem map_mod_principal (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  le_pow_of_exponent_le ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (NumberFieldPolynomials_5.ad definable_vector_combination le_rfl le_rfl)
theorem matrix_condition_quadratic_update (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  le_pow_of_exponent_le ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (exists_bounded_conjugate_cocharacter definable_vector_combination le_rfl q)
end
theorem indicator_transform_le_smul (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := (polynomial_sum_range_bound le_rfl).trans (g.le R)
theorem le_iterate_bounded_step (g : GradedFractionGenerators F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (indicator_transform_le_smul g) i R
theorem iterate_mono_3 (g : GradedFractionGenerators F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← iterate_bound_add]; exact (g.le _).trans (g.mono h)
theorem differential_elimination_bound (g : GradedFractionGenerators F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ mem_succ_of_bounded_iteration F R :=
  (up h l).trans ((iterate_mono_3 g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (indicator_transform_le_smul g) (by omega) R)))
theorem weight_condition_mono {K β : Type} [Field K] [WeightedAutomorphyFactor K β] {z : β} (h : dependent_automorphy_entries K R z) (l : R ≤ R') : dependent_automorphy_entries K R' z := fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (h i) l
theorem sq_le_sq_add_error {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds R α) (l : R ≤ R') : IteratedIdealBounds R' α := fun i k => AckermannBounds_1.is_dependent_over_set_mono_1 (h i k) l
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, weight_condition_mono h.2.2 l⟩
theorem polynomial_expression_estimate (h : HeightGrowthBounds D R) : NumberFieldPolynomials_5.PolynomialExpressionBound D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem polynomial_expression_bound_mono_1 (h : NumberFieldPolynomials_5.PolynomialExpressionBound D R) (l : R ≤ R') : NumberFieldPolynomials_5.PolynomialExpressionBound D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem abs_lie_matrix_entry_le (h : NumberFieldPolynomials_5.PolynomialExpressionBound D R) (i k) : |scaled_mul_mem_filtration D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem dependent_range_iff_algebraic {z : ℂ} (h : is_dependent_over_set R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, dependent_pair_germ_bound⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans dependent_pair_germ_bound⟩
theorem adjoin_finrank_le_dependency_degree {z : ℂ} (h : is_dependent_over_set R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (dependent_range_iff_algebraic h)]
  obtain ⟨P, p0, pd, -, dependent_pair_germ_bound⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans dependent_pair_germ_bound))).trans (Polynomial.natDegree_map_le.trans pd)
theorem exists_bounded_annihilator_rat {q : ℚ} (h : is_dependent_over_set R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.box_parametrization_principle.arithmetic_valuation_condition_holds R q (K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem exists_common_denominator {q : ℚ} (h : is_dependent_over_set R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (exists_bounded_annihilator_rat h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (exists_bounded_annihilator_rat h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end PolynomialMethods.PolynomialGrowth
