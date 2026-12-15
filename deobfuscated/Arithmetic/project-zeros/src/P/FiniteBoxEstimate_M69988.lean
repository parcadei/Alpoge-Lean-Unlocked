module

public import P.RecursiveDegreeScaleEstimate_M80571
public import P.WeightUpdateEqAddIndicator_M13560
public import P.SmallRangeSequence_M22798
public import P.ExistsIntegralReindexing_M93583
public import P.SiegelUniformizationApply_M10850
public import P.ConjugateActionErrorLeQuarter_M34304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2 ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : BlowupSequenceOpenCover L)

theorem encoding_size_family_bound_1 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → galois_weight_type L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (h_loc_15316 : ∀ i, E.EncodingSizeBounds m (a i) (q i)) (hY : ∀ i, siegel_uniformization_1 (Y i)) :
    E.w.galois_approximation_condition (RationalUltrascale.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.conjugate_integer_family 1 (Y i)) (E.residue_family_element a q Y) := by
  have hT : ∀ i, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a i) := fun i =>
    ⟨(h_loc_15316 i).1, (h_loc_15316 i).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_15316 i).2.2.2.1⟩
  have h := E.ℛ.parameter_estimate m a q Y (fun _ => 1) hcard hT (fun i => (h_loc_15316 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem polynomial_family_residue_bound {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → galois_weight_type L) (h_mem_1067 : ∀ z, galois_weight_type.power_series_evaluation_condition E.g m (a z)) {V : ι → characteristic_locus → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.galois_approximation_condition (RationalUltrascale.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.galois_approximation_condition (RationalUltrascale.depth E.sc m) (fun i => a (split_two_indices x y hxy i.1) i.2)
      (fun β => V (split_two_indices x y hxy β)) z := by
  have hω : E.w.GeneratedFunctionAlgebra (RationalUltrascale.depth E.sc m).ω := E.log_terms_le_fractional_powers.2.2.1.generated_algebra_of_ideal_bounds
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [RationalUltrascale.depth_index hm hmn]
    exact ((h_mem_1067 i.1) i.2).1
  have h2 := com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.exists_integral_reindexing E.w hω (split_two_indices x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem finite_box_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)} (hX : E.coordinate_extension_condition X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, siegel_uniformization_1 (Function.update X x (E.w.galois_translate 1 (X x) fun o => u * E.w.conjugate_integer_family 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := ArithmeticMeasureData.ArithmeticIntegration_2.exists_uniform_pair_shift E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact siegel_uniformization_1.prime_power_lift_condition_reindex (ArithmeticMeasureData.ArithmeticIntegration_2.siegel_uniformization_apply E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact ArithmeticMeasureData.ArithmeticIntegration_2.siegel_uniformization_apply E.w X hX z

end ExtendedRiemannHypothesis_1.GaloisMeasure_9

end
