module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.Place_M18843
public import P.BoundedParameterSetOfLoc_M68071
public import P.SiegelUniformizationCompEquiv_M37323
public import P.DistNormalizeLeOfZero_M88122
public import P.NormKroneckerEqMul_M07387

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_density_gluing_exponent : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.arithmetic_parameter_condition_1 m r q → siegel_uniformization_1 X →
      E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) = 0 ∧
        dist (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht h_loc_24212 _ hX => ⟨(E.S.exists_alg_closed_valuation_extension.filtration_projection_properties _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have int_109 : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hloc : Loc (E.exists_residue_specialization r X) := hX.1.smooth_curve_pair_function fun ω ω' h => by
    simp only [BlowupSequenceOpenCover.exists_residue_specialization, Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, h]
  have hH : H (E.exists_residue_specialization r X) ≤ Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) :=
    Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_loc_24871 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have h_le_6111 : 0 ≤ Real.log E.Z := Real.log_nonneg int_109
  have h_loc_17006 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have exh_100 : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr h_loc_24871 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left h_loc_17006 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [local_value_sq_eq hloc]
    exact hH.trans exh_100
  have h0 := matrix_norm_nonneg (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))
  have hn : isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)) ≤ E.Z := by nlinarith
  have hc' : isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)).exists_maximal_ideal_of_valuation ≤ isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)) := by
    have h2 := Mri_100.centered_norm_sq (by rw [Fin_101.weight_integral_eq_double_sum]; exact E.w.W.mass) (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))
    have h3 := matrix_norm_nonneg (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)).exists_maximal_ideal_of_valuation
    nlinarith [sq_nonneg (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)).mul_volume_ball_le_lintegral_of_circle_average]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [BlowupSequenceOpenCover.A, Real.coe_toNNReal']
    exact h_loc_24212.trans (le_max_left _ _)
  calc dist (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X))) ProjectiveKobayashiChain.o
        = isi_100 (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)).exists_maximal_ideal_of_valuation := E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value _
    _ = t * isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r X)).exists_maximal_ideal_of_valuation := by rw [Mri_100.filtration_value_smul, gauss_valuation_smul, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity

end
