module

public import P.ExistsIterateCloseToConstant_M86898
public import P.ProjectionEqZeroOfPolar_M85606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_affine_pairing_lower_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    (E.A : ℝ) * matrix_family_bilinear_form F.B (exists_iterate_close_to_constant F 0) ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (E.A • exists_iterate_close_to_constant F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_loc_15316 := F.exists_uniform_encoding_bounds
  have h_loc_3113 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have hu0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have hu1 : siegel_uniformization_1 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    FiniteMeasureModels.uniformization_right (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : siegel_uniformization_1 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := F.X.U) hu1
  have hu3 := (joint_iff_marginals_and_independence
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : siegel_uniformization_1 (F.X.X 0) := by simpa using hu3
  have hn : mem_polar_cone_1 F.B := E.ℛ.preserved_under_nonneg_shift (F.X.X 0) h_loc_3113 h_loc_15316.2.2.2.2 hunif
  have hB : F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 := GaloisAverages.projection_eq_zero_of_polar E.w.toExt hn
  have key := (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le F.B (E.A • exists_iterate_close_to_constant F 0)).1
  rw [GaloisAverages.pairing_lift_eq E.w.toExt hB, matrix_family_bilinear_form_smul_right] at key
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7

end
