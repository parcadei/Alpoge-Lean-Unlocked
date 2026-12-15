import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit weighted_monomial_index)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem paired_relation_indices (hR : ScaledRoundingBounds K dep τ) :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.zero_one_two_injective h), fun β β' => ?_⟩
  exact hR.dependency_ne_inr_true β β' _

omit [DecidableEq ι] in
private theorem adapted_coefficients_reindex (hR : ScaledRoundingBounds K dep τ) (ω : ι → ℝ≥0) (β : FilteredNilpotentGenerators dep)
    (h : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) (h' : top K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    (fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (exists_valuation_adapted_coordinates K dep τ (β, false), j)) =
      fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) = 0 := (hR.adapted_coordinate_eq ω).1 (β, false) j
  change exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) + relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) =
    0 + exists_rational_intertwiner_of_weight_vanishing K dep τ ω ((β, true), j)
  rw [h₁, hR.endpoint_eq_weighted_monomial β j]
  simp [exists_rational_intertwiner_of_weight_vanishing, h, h']

theorem nonnegative_weight_theorem : index_block_core_extension_condition := by
  intro finite_family_eq measure_independence_eq finite_family_eq_1 finite_type_eq real_identity A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := finite_family_eq K dep τ hK hS
  have L := measure_independence_eq K hK R.Z (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep))
  have height_bihomogeneous_le := (finite_family_eq_1 K).1 (FiniteRelationWitnesses K dep)
  have hloc := R.finite_index_condition_3.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have abv_100 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  set top : FilteredNilpotentGenerators dep → FiniteRelationWitnesses K dep := fun β => exists_valuation_adapted_coordinates K dep τ (β, false)
  set bot : FilteredNilpotentGenerators dep → FiniteRelationWitnesses K dep := fun β => Sum.inr (β, true)
  have hsep : FilteredValuationUnit top bot := paired_relation_indices hR
  have h_loc_20196 : ∀ β, exponent_vector_bound.int (top β) = false ∧ exponent_vector_bound.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have h_loc_7057 : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.representation_data (R.lie_representation ω) h2
  have h_loc_2744 : K.LieRepresentationData R.Z (weighted_incidence_operator top bot (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor _)) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.finite_polynomial_system_estimate top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 h_loc_7057
  have positive_matrix_family_data := (height_bihomogeneous_le.finite_polynomial_system_estimate top bot (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) hsep).2.2 h_loc_20196 fun _ => 0
  have h_loc_8203 : uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := measure_independence_eq K hK R.Z (weighted_incidence_operator top bot (fun _ => (0 : A.Pol_101)) (K.exists_complementary_rank_minor (FiniteRelationWitnesses K dep)))
  have derivation_residue_set := L₀.carry R.Z (relation_shift_1 K dep τ z) _ g _ _ _ 99 1 _ hloc h_loc_8203 positive_matrix_family_data h_loc_2744
  have sum_mul_vec_smul : K.LieRepresentationData R.Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.finite_polynomial_system_estimate top bot _ _ _ _ _ _ hsep fun β => ?_).1 derivation_residue_set
    by_cases h : z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = 0
    · exact Or.inl (by simp [h, BlockMatrixModel.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (norm_kronecker_eq_mul · l) (adapted_coefficients_reindex hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have pro_100 : K.S.Inv_100 R.Z ((10 : ℕ) * K.π) :=
    ((finite_type_eq K hK).2 R.Z (hom_100 K dep τ) R.finite_index_condition_3 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := real_identity K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ pro_100 sum_mul_vec_smul h_loc_7057 (by norm_num) (by norm_num) abv_100
  have one_le := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) (by norm_num)
  have h_loc_24226 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.eval_append_rename_right 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω) ≤ m * (7 * K.eval_append_rename_right 60) := by
    unfold finite_matrix_family_condition.theta_subobject
    rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ProjectiveKobayashiChain.o).1]
    refine ((A.exi_101 q).dist_fixed_tripotent_le _ _).trans ?_
    rw [NormalizedMeasureAction.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_loc_24226 (Nat.cast_nonneg m)
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_loc_22077 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.bounded_complexity_polynomial_locus.1])
  have hfin : K.L * (7 * K.eval_append_rename_right 60) ≤ K.eval_append_rename_right 10 * K.J := by
    have e₁ := hK.hundred_mul_later_le_earlier (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.scale_function_pos 73
    have e₃ := BlockMatrixModel.ScaleSeparationBounds_1.intertwine_shifted_evaluation (K := K) 60
    have blo_104 := hK.scale_j_pos
    calc K.L * (7 * K.eval_append_rename_right 60) = 7 * (K.eval_append_rename_right 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.eval_append_rename_right 73 * K.J := by nlinarith
      _ ≤ K.eval_append_rename_right 10 * K.J := mul_le_mul_of_nonneg_right e₁ blo_104.le
  calc Real.log (q : ℕ) * dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.eval_append_rename_right 60)) := mul_le_mul_of_nonneg_left hν exh_100
    _ = (m * Real.log (q : ℕ)) * (7 * K.eval_append_rename_right 60) := by ring
    _ ≤ K.L * (7 * K.eval_append_rename_right 60) := mul_le_mul_of_nonneg_right h_loc_22077 (by linarith)
    _ ≤ K.eval_append_rename_right 10 * K.J := hfin

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
