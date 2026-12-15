import P.ThetaValueFactorization_M02744
import P.FiniteMatrixEstimateHolds_M02584
import P.ExistsBoundedCounterexampleCondition_M25243

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ}

theorem period_matrix_double_entry (b : FiniteRelationWitnesses (Fin g) M) (t : Option (upper_triangular_indices g)) :
    ∃ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} B fun ξ => M ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate b) t := by
  have key := lattice_fiber_weight_bound (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l q.1.1 * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [weighted_term_bound, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_norm_weighted_term h.2 (field_range_le_of_ratios_generate b) []).of_norm
    | some q => simpa using (summable_norm_weighted_term h.2 (field_range_le_of_ratios_generate b) [q.1.1, q.1.2]).of_norm

private theorem is_of_fin_order_relation_coeff (hM : M ≠ 0) (b : FiniteRelationWitnesses (Fin g) M) : IsOfFinOrder (complex_relation_coefficient b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, relation_factor_pow_eq_one b⟩

private theorem CharacteristicPhaseAction.period_coordinate_pairing_formula (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phase_pow_eq_one b⟩

theorem CharacteristicPhaseAction.null_phase_condition (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : FiniteRelationWitnesses (Fin g) M) :
    ∃ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} B fun ξ => s.null (exists_pos_period_on M ξ) b := by
  refine ⟨_, (((finite_matrix_estimate_holds g M (s.map b) none).mul_mem_add_filtration (is_of_fin_order_relation_coeff hM (s.map b))).mul_mem_add_filtration
    (s.period_coordinate_pairing_formula hM b)).congr fun ξ hξ => ?_⟩
  rw [CharacteristicPhaseAction.null, theta_value_factorization hξ.1, glued_value_none hξ.1, Option.elim_none, one_mul]

theorem CharacteristicPhaseAction.exists_bound_scaled_gram_form (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (f : Frame g M) :
    ∃ B, has_bounded_polynomial_representation_1 {ξ | Adj_101 (exists_pos_period_on M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (upper_triangular_indices g))) * s.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ) f := by
  choose B hB using fun q : Option (upper_triangular_indices g) × Option (upper_triangular_indices g) =>
    period_matrix_double_entry (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have dif_105 := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j => M ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.period_coordinate_pairing_formula hM _
  have h2 : IsOfFinOrder (∏ i, complex_relation_coefficient (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => is_of_fin_order_relation_coeff hM _
  refine ⟨_, (((dif_105.mul_mem_add_filtration h2).mul_mem_add_filtration h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => period_matrix_entry_1 (exists_pos_period_on M ξ) (field_range_le_of_ratios_generate (s.map (f i))) j := rfl
  rw [e, det_smul, CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound hξ, period_coordinate_expression]
  simp only [Function.comp]
  ring

end NumberFieldEmbeddings_1
