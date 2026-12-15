module
public import P.EvaluationConditionSmul_M42866
public import P.PadicCoefficientPi_M81318
public import P.FrameReciprocalIdentity_M84813
public import P.EventFunctionalMono_M01722
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def swap_first_two_equiv (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem exists_witt_coordinate_parameters : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, ∀ j : Fin F.M,
    ∃ Ê : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (2 * F.r)),
      siegel_uniformization_1 (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω))) ∧
      thi_100 (fun ω => Ê ω ≠ E.exists_residue_specialization (2 * F.r) (E.add_residue_representatives F.X (F.sequence_index_bound j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, h_loc_21359⟩ := exists_uniform_residue_lift (L := L)
  obtain ⟨c₂, h_loc_18551⟩ := joint_residue_probability_bound (L := L)
  obtain ⟨c₃, h_loc_9256⟩ := exists_uniform_differential_point_bound_1 (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, h_le_8100, -, -⟩ := h_loc_9256 E (AffineRelationSystem.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (h_le_8100 F.q₁ (by simp)).2.1
  let e : mem_of_coordinate_extension E.w.D F.q × (Fin F.M → mem_of_coordinate_extension E.w.D F.q₁) ≃
      mem_of_coordinate_extension E.w.D F.q₁ × (mem_of_coordinate_extension E.w.D F.q × ({i : Fin F.M // i ≠ j} → mem_of_coordinate_extension E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => mem_of_coordinate_extension E.w.D F.q₁)).trans
      (swap_first_two_equiv _ _ _)
  have h_le_129 : siegel_uniformization_1 (fun ω => (F.sequence_index_bound j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω))) := FiniteMeasureModels.siegel_uniformization_comp_equiv F.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨h_arg_9710, h_arg_5890, h_arg_9968⟩ := h_loc_21359 E (AffineRelationSystem.mono (by simp) hE) (2 * F.r) F.q₁ (F.sequence_index_bound j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω)) h_le_129 hs₁
  let e₂ : mem_of_coordinate_extension E.w.D F.q₁ × (mem_of_coordinate_extension E.w.D F.q × ({i : Fin F.M // i ≠ j} → mem_of_coordinate_extension E.w.D F.q₁)) ≃
      (mem_of_coordinate_extension E.w.D F.q × mem_of_coordinate_extension E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → mem_of_coordinate_extension E.w.D F.q₁) :=
    (swap_first_two_equiv _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have h_loc_4541 : siegel_uniformization_1 (fun ω => (F.X ω, F.sequence_index_bound j ω)) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω => (F.X ω, F.sequence_index_bound j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω) (FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_129 e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_loc_16659 := (h_loc_18551 E (AffineRelationSystem.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.sequence_index_bound j) h_loc_4541 hq).2
  let κ : mem_of_coordinate_extension E.w.D F.q × ({i : Fin F.M // i ≠ j} → mem_of_coordinate_extension E.w.D F.q₁) → mem_of_coordinate_extension E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => h_arg_9710 ω + E.exists_residue_specialization (2 * F.r) F.X ω) = fun ω => h_arg_9710 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact ArithmeticVolume_5.frame_reciprocal_identity E (2 * F.r) F.X ω d
  refine ⟨fun ω => h_arg_9710 ω + E.exists_residue_specialization (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := siegel_uniformization_1.siegel_uniformization_add_right_function (E := h_arg_9710) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω)) h_arg_5890 κ
    have h2 : siegel_uniformization_1 (exi_114 (fun ω => h_arg_9710 ω + E.exists_residue_specialization (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.sequence_index_bound i.1 ω))) := by
      rw [hres]
      exact h1
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.tau_pos.le
    refine (Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover (B := fun ω => h_arg_9710 ω ≠ E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω)
      (C := fun ω => E.exists_residue_specialization (2 * F.r) (E.add_residue_representatives F.X (F.sequence_index_bound j)) ω ≠
        E.exists_residue_specialization (2 * F.r) F.X ω + E.exists_residue_specialization (2 * F.r) (F.sequence_index_bound j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [h_arg_9968, h_loc_16659]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldProbability

end
