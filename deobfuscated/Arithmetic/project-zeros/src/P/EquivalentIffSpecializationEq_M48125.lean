module

public import P.WeightedSequenceElement_M13559
public import P.PolynomialExpressionBoundMapOfMonomial_M36053
public import P.DifferentialCoverTransform_M59972
public import P.WeightedFiberEstimate_M51880

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.FieldMeasureDecomposition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

theorem equivalent_iff_specialization_eq (F : E.WeightSequenceData) (k : ℕ) (ω ω' : characteristic_locus) :
    E.exists_residue_specialization k F.X.indexed_characteristic_locus ω = E.exists_residue_specialization k F.X.indexed_characteristic_locus ω' ↔ F.X.exists_residue_specialization k ω = F.X.exists_residue_specialization k ω' := by
  have hP : F.S.P = E.P := F.exists_smul_translate_of_periodic
  simp only [BlowupSequenceOpenCover.exists_residue_specialization, Local_1.ResidueConfigurations_1.invariant_pair_family.exists_residue_specialization, Local_1.ResidueConfigurations_1.change_residue_modulus, funext_iff, basis_coordinates_mod,
    Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, repr_lift_apply, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem indexed_valuation_eq_residue (F : E.WeightSequenceData) (k : ℕ) : witt_lift_matrix_condition E.w.W (E.exists_residue_specialization k F.X.indexed_characteristic_locus) = witt_lift_matrix_condition E.w.W (F.X.exists_residue_specialization k) :=
  valuation_matrix_eq_of_same_fibers (fun ω ω' h => (equivalent_iff_specialization_eq F k ω ω').2 h) (fun ω ω' h => (equivalent_iff_specialization_eq F k ω ω').1 h)

theorem valuation_pair_sum_identity (F : E.WeightSequenceData) (j : ℕ) :
    witt_lift_matrix_condition E.w.W (fun ω => (F.X.exists_residue_specialization (j + 1) ω, F.X.V ω, F.X.A ω)) =
      witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) ⊞₂ (witt_lift_matrix_condition E.w.W F.X.V ⊞₂ witt_lift_matrix_condition E.w.W F.X.A) := by
  have hu := F.X.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨-, h_arg_1734, hI⟩ := (uniform_pair_iff (E := F.X.indexed_characteristic_locus) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (uniform_pair_iff (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 h_arg_1734
  have h1 : Ari_102.PrimeLocalAnalysis.Indep (F.X.exists_residue_specialization (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [Local_1.ResidueConfigurations_1.invariant_pair_family.exists_residue_specialization, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : Ari_102.PrimeLocalAnalysis.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [indexed_valuation_eq_residue F (j + 1), ← (independent_sum_and_orthogonality h2).1, ← (independent_sum_and_orthogonality h1).1]

theorem exists_additive_set_containing_valuations {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ ∀ i, witt_lift_matrix_condition E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.is_dense_of_hypotheses _
  obtain ⟨hU, hI⟩ := joint_iff_marginals_and_independence.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := exists_pairing_cone_subset_polar (W := E.w.W) hI (x := fun i => witt_lift_matrix_condition E.w.W (X i))
    fun i => ⟨mem_polar_cone_of_local (hU i).1, bounded_parameter_set_of_loc (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1.FieldMeasureDecomposition

end
