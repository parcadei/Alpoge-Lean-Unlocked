module
public import P.EvaluationConditionSmul_M42866
public import P.IntervalIndexUnique_M43692
public import P.BoundedParameterSetFamily_M35002

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_parameter_pos (E : BlowupSequenceOpenCover L) : (0 : ℝ) < E.A := by
  have hβ := E.g.beta_condition
  have int_109 : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ int_109).le]
  exact mul_pos hβ int_109

theorem encoding_size_bounds_1 (E : BlowupSequenceOpenCover L) (F : E.ArithmeticMeasureIndices) : E.EncodingSizeBounds F.m F.c F.q := by
  have hr := F.r_le
  refine ⟨F.one_le_m, F.m_le_n, F.m_le_z, NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    split_ifs
    · exact zero_le_one
    · exact Real.toNNReal_le_one.2 ((div_le_one (witt_parameter_pos E)).2 (F.sigma_le_beta_mul_z k))
    · exact zero_le_one
  · intro τ j k
    unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    split_ifs
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k)) (witt_parameter_pos E).le)
      | (rename_i ha hb; exact absurd ⟨ha.1, ha.2.1, by omega⟩ hb)
  · intro τ j k hk
    unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    split_ifs with h0 h1
    · rfl
    · exact absurd h1.2.2 (by omega)
    · rfl

theorem auxiliary_bound_omit_coordinate (E : BlowupSequenceOpenCover L) (F : E.ArithmeticMeasureIndices) (w : Fin F.M → ℝ≥0) (j : Fin F.M) (hw : w j = 0) :
    bou_100 (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω)) (F.ExtendedAuxiliaryPolynomialBounds w) := by
  obtain ⟨-, -, h_loc_3096, -⟩ := arithmetic_indices_spec F
  have hc := encoding_size_bounds_1 E F
  have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m F.c := ⟨hc.1, hc.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hc.2.2.2.1⟩
  refine com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family E.w Finset.univ fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw, MetricCone.nnreal_zero_smul]
    exact ProjectiveKobayashiChain.bounded_parameter_set_at_zero _
  · refine ModularMeasures.bounded_and_zero_smul ?_ (w i)
    refine (E.ℛ.fix (E.add_residue_representatives F.X (F.sequence_index_bound i)) hT F.adm (h_loc_3096 i)).mono ?_
    intro ω ω' h
    have h1 : F.X ω = F.X ω' := congrArg Prod.fst h
    have h3 : F.sequence_index_bound i ω = F.sequence_index_bound i ω' := congrFun (congrArg Prod.snd h) ⟨i, hij⟩
    exact congrArg₂ (fun (a : mem_of_coordinate_extension E.w.D F.q) (b : mem_of_coordinate_extension E.w.D F.q₁) j => a j + (((b j).val : ℕ) : ZMod F.q)) h1 h3

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability

end
