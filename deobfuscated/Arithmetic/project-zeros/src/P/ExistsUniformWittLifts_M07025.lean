module

public import P.MulVecEqDerivativeSum_M49084
public import P.PadicCoefficientPi_M81318
public import P.ResidueSpecializationApply_M88676
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinitePolynomialSystemEstimate_M26091
public import P.EventFunctionalMono_M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_matrix_pair {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) :
    siegel_uniformization_1 fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => IntegralMatrixRealization F j ω) := by
  have h := F.X.uniformization_of_basis_images F.S.r le_rfl
  let e : ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ≃
      ((Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : siegel_uniformization_1 (exi_114 (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => IntegralMatrixRealization F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h e
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem prime_pow_dvd_scale {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.exists_smul_translate_of_periodic, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem matrix_residue_specialization {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) (j : Fin F.S.r) (ω : characteristic_locus) :
    E.exists_residue_specialization F.r (F.X.X' j) ω = (fun c => (((IntegralMatrixRealization F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.exists_residue_specialization F.r (fun ω => F.X.U ω j) ω := by
  have d := prime_pow_dvd_scale F j
  funext c
  rw [Pi.add_apply, GaloisMeasureFamilies.residue_specialization_apply_1, GaloisMeasureFamilies.residue_specialization_apply_1, GaloisMeasureFamilies.val_cast_eq_cast_hom d,
    GaloisMeasureFamilies.val_cast_eq_cast_hom d]
  simp only [IntegralMatrixRealization, Local_1.ResidueConfigurations_1.change_residue_modulus, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem exists_uniform_witt_lifts : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    ∃ Ê : Fin F.S.r → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ F.r),
      siegel_uniformization_1 (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => IntegralMatrixRealization F j ω)) ∧
        ∀ j, thi_100 (fun ω => Ê j ω ≠ E.exists_residue_specialization F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := BlowupSequenceOpenCover.joint_coordinate_uniformization (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.sum_fiber_eq_sum_sigma
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.seven_le_mem P hP
    linarith [(E.sc.exists_computable_growth_exponent P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.nilpotent_period_map_det_norm_criterion := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.hundred_le_u_of_scale_separation
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.nilpotent_period_map_det_norm_criterion := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, h_arg_6468, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j)) F.r
    (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun j ω => F.X.U ω j) (fun ω j => IntegralMatrixRealization F j ω) (siegel_uniformization_matrix_pair F) hq
  let κ : ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j)) → Fin F.S.r → mem_of_coordinate_extension E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => IntegralMatrixRealization F i ω) j, ?_, fun j => ?_⟩
  · exact siegel_uniformization_1.siegel_uniformization_add_right_function h_arg_6468 κ
  · refine (ResidueSums.event_functional_mono fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [matrix_residue_specialization, ← h]
      exact add_comm _ _
    · linarith [E.sc.tau_pos]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8

end
