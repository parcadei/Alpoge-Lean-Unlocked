module
public import P.ScaledMeasureBound_M81092
public import P.ZeroBoundedAndMemPolar_M79256
public import P.FinsetSumMem_M44888
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.GaloisAction_7

open com_125 com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_measure_reindex {w : FlatUltrafilterModel L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : RationalUltrascale} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.scaled_measure_family sc (q β) (a β)) {R D ε : ℝ} (h : scaled_measure_bound w (fun α => J (e α)) R D ε) :
    scaled_measure_bound w J R D ε := by
  classical
  intro X hX
  have hX' : siegel_uniformization_1 fun o (α : σ) => X (e α) o :=
    siegel_uniformization_comp_equiv hX (Equiv.piCongrLeft' (fun β => mem_of_coordinate_extension w.D (q β)) e.symm)
  have h_loc_9239 : w.joint_coordinate_element J X = w.joint_coordinate_element (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.is_dense_of_hypotheses
    obtain ⟨h_loc_20584, hXI⟩ := (joint_iff_marginals_and_independence (E := X)).mp hX
    have center_eq_comap_1 := FlatUltrafilterModel.joint_coordinate_bounded_and_polar w J X h_loc_20584
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hXI (x := fun β => w.coordinate_measure (J β) (X β))
      fun β => ⟨(center_eq_comap_1.1 β).2, (center_eq_comap_1.1 β).1⟩
    have is_unit_of_matrix_base_change := finset_sum_character_map hK e.toEmbedding Finset.univ
      (u := fun β => w.coordinate_measure (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at is_unit_of_matrix_base_change
    unfold FlatUltrafilterModel.joint_coordinate_element
    exact is_unit_of_matrix_base_change
  rw [h_loc_9239, ← Fintype.card_congr e]
  exact h _ hX'

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.GaloisAction_7
