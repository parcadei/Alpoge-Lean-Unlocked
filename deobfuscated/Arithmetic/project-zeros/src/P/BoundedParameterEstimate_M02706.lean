module

public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_21
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem siegel_uniformization_apply {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (i : ν) : siegel_uniformization_1 (X i) :=
  (joint_iff_marginals_and_independence.mp hX).1 i

theorem bounded_parameter_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i))
    (hf : ∀ i, bou_100 (X i) (y i)) :
    prime_power_fiber_scaling_finset_sum Finset.univ y = y none ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun i => y (some i)) :=
  ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate hX y hy hf

theorem polar_family_comparison {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i))
    (hy' : ∀ i, mem_polar_cone_1 (y' i)) (hf : ∀ i, bou_100 (X i) (y i)) (hf' : ∀ i, bou_100 (X i) (y' i)) :
    matrix_family_bilinear_form (y none) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : mem_polar_cone_1 (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have h_loc_12846 : ∀ i, mem_polar_cone_1 (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have h_loc_22953 : ∀ i, mem_polar_cone_1 (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, bou_100 (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => pri_109 g
  have h_loc_22215 : ∀ i, bou_100 (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => pri_109 g
    · exact hf' (some j)
  have hb : prime_power_fiber_scaling_finset_sum Finset.univ u = y none :=
    PrimeIndexedMeasures.sum_character_eq_single (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : prime_power_fiber_scaling_finset_sum Finset.univ u' = prime_power_fiber_scaling_finset_sum Finset.univ fun i => y' (some i) := by
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_estimate hX u' h_loc_22953 h_loc_22215]
    show (0 : w.W.M.F) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun i => y' (some i)) = _
    simp
  have key := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX u u' h_loc_12846 h_loc_22953 huf h_loc_22215
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show matrix_family_bilinear_form (y none) 0 = 0
    simp
  · show matrix_family_bilinear_form 0 (y' (some j)) = 0
    simp

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_21

end
