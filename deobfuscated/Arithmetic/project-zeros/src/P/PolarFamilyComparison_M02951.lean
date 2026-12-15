module

public import P.SmallRangeSequence_M22798
import P.SumCharacterEqJointCondition_M34807
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.LieRepresentationOfAdjointGeneration_M73837
import P.PrimePowerLiftConditionReindex_M74183
import P.EventFunctionalMono_M01722
import P.SumCharacterMap_M52599

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem bounded_polar_family {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : prime_power_fiber_scaling_finset_sum Finset.univ (y ∘ e) = prime_power_fiber_scaling_finset_sum Finset.univ y := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.sum_character_map e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => hlo_123 (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem polar_family_comparison_1 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hy' : ∀ i, mem_polar_cone_1 (y' i))
    (hf : ∀ i, bou_100 (X i) (y i)) (hf' : ∀ i, bou_100 (X i) (y' i)) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ y') = ∑ i, matrix_family_bilinear_form (y i) (y' i) := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨-, -, hip, -⟩ := independent_box_cone_estimate (W := w.W) (Z' := fun _ : characteristic_locus => ()) hI
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hI.1)) (fun i => com_125.Field.Quantitative_1.GaloisOrbit_5.bounded_polar_box_cone w.toMaskedCoefficientBounds (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
  simpa [matrix_family_bilinear_form] using hip


theorem polar_cone_family_comparison_1 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hy' : ∀ i, mem_polar_cone_1 (y' i))
    (hf : ∀ i, bou_100 (X i) (y i)) (hf' : ∀ i, bou_100 (X i) (y' i)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ y) (prime_power_fiber_scaling_finset_sum Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  com_125.Field.Quantitative_1.dist_sum_sq_eq_sum w.toMaskedCoefficientBounds (joint_iff_marginals_and_independence.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
