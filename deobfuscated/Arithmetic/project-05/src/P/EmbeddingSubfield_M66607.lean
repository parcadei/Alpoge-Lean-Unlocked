import P.FiniteSetLogBound_M62387
import P.ArithmeticComputationCondition_M36197
import P.PrimeMatrixConditionOfAux_M83757
import P.IdealComplexityFieldBound_M09342
import P.BlockSizeSpec_M62478

namespace w_arith.Tow_100
open E translated_modular_norm

theorem embedding_subfield : finite_log_condition_4 := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact vanishing_of_opposite_linear_forms _ _
  refine flat_bound_of_surjective_tests F.ideal_complexity_bound F.ideal_complexity_field_bound A.prime_matrix_condition_of_aux ValuationOperatorBounds.dependent_of_analytic_membership _ _ d t _ _ hd (ValuationOperatorBounds.arithmetic_computation_condition (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := successors_le_common_bound ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t))
    (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) hd (two_le_height_degree_bound d t)
  have hcard : Fintype.card (IntegralLieBracketBasis (height_degree_bound_3 d t)) = 17 + 3 * height_degree_bound_3 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ affine_chart_of_stalk_condition d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show uniform_parameter_bounds d (IntegralLieBracketBasis (height_degree_bound_3 d t)) (Fin 7) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) + 1) (d + 1)
    (pow_mul_unit_identity d (height_degree_bound_3 d t) ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)))
    (B (affine_chart_of_stalk_condition d t) (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t))
      (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)))))
    ((B (affine_chart_of_stalk_condition d t) (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t))
      (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)))) + 1) *
      blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t))))
  generalize pow_mul_unit_identity d (height_degree_bound_3 d t) ValuationOperatorBounds.dependent_of_analytic_membership (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t) (ValuationOperatorBounds.level_bound (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) (ValuationOperatorBounds.auxiliary_scale (height_one_prime_weight ValuationOperatorBounds.dependent_of_analytic_membership d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := block_size_spec.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  have hle : affine_chart_of_stalk_condition d t ≤ blockSize_1 k := by
    refine max_le ?_ (h4.trans h_le_515)
    rw [← hcard]
    calc Fintype.card (IntegralLieBracketBasis (height_degree_bound_3 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ blockSize_1 k := hs
  exact block_size_spec.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (affine_chart_of_stalk_condition d t) (blockSize_1 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end w_arith.Tow_100
