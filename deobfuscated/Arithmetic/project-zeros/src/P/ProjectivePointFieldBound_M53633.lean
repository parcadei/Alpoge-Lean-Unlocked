module

public import P.TendstoCoeffSumSmul_M37836
public import P.LogCardEquivariantMapsLe_M15148
public import P.ExistsAnnihilatorModPrincipal_M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

private theorem projective_point_field_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    projective_point_field_condition E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := joint_coordinate_measure (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have hu1 : siegel_uniformization_1 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    FiniteMeasureModels.uniformization_right (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : siegel_uniformization_1 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := F.X.U) hu1
  have hu3 := (joint_iff_marginals_and_independence
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.frame_vanishing_and_independence F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.exists_uniform_encoding_bounds) (fun _ => h_loc_24386) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [prime_power_fiber_scaling_finset_sum, WeightSequenceData.B] using h.1

theorem small (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    projective_point_field_condition E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, projective_point_field_condition E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := projective_point_field_bound (L := L)
  obtain ⟨c₂, h₂⟩ := PrimeMeasure_12.projective_field_condition_weight hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
