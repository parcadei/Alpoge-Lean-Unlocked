module
public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.JointUniformizationOfIndices_M00549
public import P.WeightBoundOfPointwiseLe_M11702
public import P.IntervalIndexUnique_M43692
public import P.PairingActionInvariant_M21962

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_approximation_error_le (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 F.y F.q (exists_polynomial_lift_with_support F j)) (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q (exists_polynomial_lift_with_support F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.conj F.eventually_norm_sub_fderiv_le_second_variable (joint_uniformization_of_indices F j)
  have h_le_6348 : prime_power_lift_condition_reindex g F.X = exists_polynomial_lift_with_support F j := congrArg (fun Z : characteristic_locus → _ => fun ω => (Z ω).1) hg
  have hX : siegel_uniformization_1 F.X := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω k => F.sequence_index_bound k ω) F.eventually_norm_sub_fderiv_le_second_variable
  have hy : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.y :=
    ⟨F.one_le_m, F.m_le_n, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, NumberFieldMeasure_10.weight_bound_of_pointwise_le (E := E) fun τ j' => by
      unfold galois_polynomial_bounds
      split_ifs
      exacts [F.valuation_eval_le_one.trans F.r_le, Nat.zero_le _]⟩
  have hz : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.residue_factors_through_zmod :=
    ⟨F.one_le_m, F.m_le_n, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound,
      NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E
        (fun τ j' k' => NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k'' => F.sigma_le_beta_mul_z k'') τ j' k')
        (fun τ j' k' => NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j' k')
        (fun τ j' k' hk => NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (le_trans F.r_le hk) τ j')⟩
  have specialize_coefficients : E.ℛ.pow_100 F.y F.q (exists_polynomial_lift_with_support F j) = g • F.distinguished_field_element_1 := by
    rw [← h_le_6348]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have specialize_integer_variables : E.ℛ.pow_100 F.residue_factors_through_zmod F.q (exists_polynomial_lift_with_support F j) = g • E.ℛ.pow_100 F.residue_factors_through_zmod F.q F.X := by
    rw [← h_le_6348]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u : E.w.W.M.F, E.field_to_space (g • u) = g • E.field_to_space u := by
    intro u
    unfold BlowupSequenceOpenCover.field_to_space
    rw [← smul_comm g E.A u]
    exact EquivariantResidueModel.equivariant_permutation (S := E.S) g _
  rw [specialize_coefficients, specialize_integer_variables, exists_ad_nilpotent_eigenvector_of_row_pairings, EquivariantResidueModel.pairing_action_invariant (S := E.S)]
  have int_109 : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.number_field_measure_eq) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_condition.le (inv_nonneg.mpr int_109)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
