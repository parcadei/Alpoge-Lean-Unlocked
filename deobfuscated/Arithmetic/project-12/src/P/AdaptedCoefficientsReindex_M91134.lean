import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : BlockMatrixModel d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem ScaledRoundingBounds.paired_relation_indices (hR : ScaledRoundingBounds K dep τ) :
    FilteredValuationUnit (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.zero_one_two_injective h), fun β β' => ?_⟩
  show scaled_filtration_equivariant_le K dep β (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≠ _
  exact hR.dependency_ne_inr_true β β' _

theorem ScaledRoundingBounds.adapted_coefficients_reindex (hR : ScaledRoundingBounds K dep τ) (ω : ι → ℝ≥0) (β : FilteredNilpotentGenerators dep)
    (h : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) :
    (fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (exists_valuation_adapted_coordinates K dep τ (β, false), j)) =
      fun j => (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) = 0 := (hR.adapted_coordinate_eq ω).1 (β, false) j
  show exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) + relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ (β, false), j) =
    0 + exists_rational_intertwiner_of_weight_vanishing K dep τ ω ((β, true), j)
  rw [h₁, hR.endpoint_eq_weighted_monomial β j]
  simp [exists_rational_intertwiner_of_weight_vanishing, h]

theorem nonnegative_weight_theorem : index_block_core_extension_condition := by
  intro _ finite_family_eq measure_independence_eq log_scale_condition real_identity log_estimate_4
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := finite_family_eq K dep τ hK hS
  have L := measure_independence_eq K hK (FiniteRelationWitnesses K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have abv_100 : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hundred_le_Q (Nat.le_self_pow (by norm_num) _))
  have h_loc_7057 : K.LieRepresentationData R.Z (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.representation_data (R.lie_representation ω) h2
  have weierstrass_invariants_and_torsion_mem := L.mv _ _ _ _ _ _ g R.finite_index_condition_3.1 h_loc_7057
  have derivation_residue_set := L.off _ (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) _ _ _ 99 _ hoff weierstrass_invariants_and_torsion_mem
  have sum_mul_vec_smul : K.LieRepresentationData R.Z (exists_polynomial_circuit_coefficients K dep τ + relation_weight_zero_on_left K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.eval_append_rename_right 60 + K.eval_append_rename_right 60 + 1) 99 (1 + 1 + 1) := by
    refine (log_estimate_4 K (fun β : FilteredNilpotentGenerators dep => exists_valuation_adapted_coordinates K dep τ (β, false)) (fun β => (Sum.inr (β, true) : FiniteRelationWitnesses K dep))
      (fun β => z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) R.Z _ _ _ 99 _ hR.paired_relation_indices fun β => ?_).1 derivation_residue_set
    by_cases h : ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) = τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => norm_kronecker_eq_mul f l) (hR.adapted_coefficients_reindex ω β h)
    · exact Or.inl (hz _ h)
  have pro_100 := (log_scale_condition K hK R.Z R.Z (hom_100 K dep) g R.finite_index_condition_3 (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (real_identity K hK R.Z _ _ _ _ _ _ 99 100 _ _ pro_100 sum_mul_vec_smul h_loc_7057 (by norm_num) (by norm_num) abv_100)
  have one_le := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) (by norm_num)
  have h_loc_24226 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.eval_append_rename_right 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω) ≤ m * (7 * K.eval_append_rename_right 60) := by
    unfold finite_matrix_family_condition.theta_subobject
    rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 ProjectiveKobayashiChain.o).1]
    refine ((A.pl q).dist_fixed_tripotent_le _ _).trans ?_
    rw [NormalizedMeasureAction.permutation_smul, ← NormalizedMeasureAction.smul_eq_left_mul_matrix, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_loc_24226 (Nat.cast_nonneg m)
  have exh_100 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_loc_22077 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.bounded_complexity_polynomial_locus.1)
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

end w_arith.E.RationalUltrascale
