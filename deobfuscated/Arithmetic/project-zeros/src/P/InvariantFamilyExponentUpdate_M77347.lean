module

public import P.SiegelUniformizationResidueBox_M78387
public import P.AnalyticMatrixBoundsMono_M00916

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem invariant_family_exponent_update {w : FlatUltrafilterModel} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]
    (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : dist_le_of_observable_family_close y S Λ e)
    (hS : Real.log (Fintype.card (prime_measure_space_1 N ch q bounded_range_condition)) ≤ S) :
    dist_le_of_observable_family_close (lift_residue_family N ch q q' bounded_range_condition y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : Inv_100 w Γ) (f : Γ' → Γ)
      (hf : ∀ X : characteristic_locus → Γ', siegel_uniformization_1 X → siegel_uniformization_1 fun o => f (X o)) {Λ' e' : ℝ},
      dist_le_of_observable_family_close ξ S Λ' e' → dist_le_of_observable_family_close (ξ.exi_108 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold thi_100
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => lift_residue_coordinates N ch q q' bounded_range_condition (p.2, assemble_residue_box N ch q q' p.1)
  have hF : ∀ V : characteristic_locus → (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition, siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => F (V o) := by
    intro V hV
    have hV' : siegel_uniformization_1 (exi_114 (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := uniform_pair_iff.mp hV'
    have hK := siegel_uniformization_residue_box N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => assemble_residue_box N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => assemble_residue_box N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (assemble_residue_box N ch q q') e) (fun _ _ e => e))
    have hP : siegel_uniformization_1 (exi_114 (fun o => (V o).2) (fun o => assemble_residue_box N ch q q' (V o).1)) :=
      uniform_pair_iff.mpr ⟨h2, hK, hI⟩
    exact uniformization_residue_transform N ch q q' bounded_range_condition _ hP
  have hG : dist_le_of_observable_family_close (FiniteIndexData.push (FiniteIndexData.square_corner_bounds_map ρ Prod.snd (y.exi_108 F hF))) S (Λ + 2 * ρ) e :=
    FiniteIndexData.analytic_matrix_bounds_push (FiniteIndexData.analytic_matrix_bounds_corner ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N ch q q' k), siegel_uniformization_1 Z →
      (lift_residue_family N ch q q' bounded_range_condition y ρ).Y Z = (FiniteIndexData.push (FiniteIndexData.square_corner_bounds_map ρ Prod.snd (y.exi_108 F hF))).Y Z := by
    intro Z int_109
    obtain ⟨U, hU, h_le_1128⟩ := exists_independent_subset_rank_bound (prime_measure_space_1 N ch q bounded_range_condition) int_109.1
    have hZU : siegel_uniformization_1 (exi_114 Z U) := uniform_pair_iff.mpr ⟨int_109, hU, h_le_1128.symm⟩
    have h_loc_16664 : siegel_uniformization_1 (exi_114 U Z) := uniform_pair_iff.mpr ⟨hU, int_109, h_le_1128⟩
    rw [uniform_trace_estimate_2 N ch q q' bounded_range_condition y ρ U Z h_loc_16664, FiniteIndexData.push_family_apply_1 _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts
