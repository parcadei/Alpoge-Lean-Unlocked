import P.IntermediateFieldIntegrality_M98974
import P.HomogeneousEliminationData_M34780

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
open w_arith.E.ValuationOperatorBounds

open MultivariatePolynomial_2 MultivariatePolynomial_2.RationalSpecialization in
theorem polynomial_degree_condition_holds_5 : witt_auxiliary_polynomial_of_elimination := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_relation_of_card_lt (A := Mat_100 n m) (C := Option (Fin q) × valuation_sequence_condition_2 p n m l c T)
    (k := k) (fun a => a.wt (vector_weight p)) (fun cc => norm_kronecker_eq_mul p n m l c T cc.2) hx0 hx1
    (by rw [kronecker_norm_eq_diagonal_sum]; simpa [paired_integrals_eq_diagonal] using hx)
    (fun cc a' => exists_invertible_matrix_of_embeddings p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => kronecker_norm_le_vector_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨map_pow_and_aeval_of_map_mul_right u, polynomial_solution_ne_zero hu0, solution_mem_supported u, ?_, fun b i => padic_subfield_transport (hsome b) i,
    fun b e i0 i => weighted_degree_of_evaluated_action (B' b) e i0 i (filtration_chain_estimate (hsome b) i),
    fun b e i0 => chart_relation_of_vanishing_sum (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (solution_mem_supported u) hd
  have height_linear_forms_le : ∀ i, a.wt (coordinate_order p i) ≤ (l + c) * T := fun i => by
    have := padic_subfield_transport hnone i (exists_map_of_aeval_eq_zero_iff a) (by rwa [one_matrix_action, eval_elimination_coordinate])
    rwa [weight_initial_term] at this
  rw [weight_initial_term, vector_weight_eq_sum_coordinate_orders]
  calc ∑ i, a.wt (coordinate_order p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => height_linear_forms_le i
    _ = n * ((l + c) * T) := by simp

open Ari_102.Pri_101.PolynomialElimination_2 in
theorem polynomial_coefficient_condition_holds_5 : parameter_shift_of_witt_auxiliary_polynomial := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (PolynomialIdentities_1.matrix_triple (WittVector p K))
  obtain ⟨Q, rfl⟩ := PolynomialIdentities_1.scaled_pair_sum_move_iff hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have adj_101 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_joint_weight_filtration_iff.2 ⟨fun i => mem_iff_support_weight_le.2 fun a ha => ?_, ?_⟩⟩
  · have height_linear_forms_le := hP.up 0 i
    rw [show PolynomialIdentities_1.matrix_triple (WittVector p K) 0 = 1 from rfl, MultivariatePolynomial_2.one_matrix_action, MultivariatePolynomial_2.eval_elimination_coordinate] at height_linear_forms_le
    have hinj : Function.Injective fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := height_linear_forms_le _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [PolynomialIdentities_1.weighted_exponent_sum, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsion_points_modular_matrix_property
    refine mem_iff_derivative_eval_bounds.2 fun I a ha => ?_
    have h := PolynomialIdentities_1.ternary_coeff_of_prime_not_dvd hP v (Nat.not_dvd_of_pos_of_lt he (torsion_points_modular_matrix_property.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg adj_101 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [PolynomialIdentities_1.weight_eq_head_add_sum, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
