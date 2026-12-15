module

public import P.SmallRangeSequence_M22798
import P.SumCharacterEqJointCondition_M34807
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.LieRepresentationOfAdjointGeneration_M73837
import P.PrimePowerLiftConditionReindex_M74183
import P.EventFunctionalMono_M01722
import P.MulVolumeBallLeLintegralOfCircleAverag_M97326
import P.FinsetSumCharacterCongr_M81169
import P.MatrixFamilyPairingComm_M10674
import P.FinsetSumCharacterCongr_M94857

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L}

theorem uniformized_polar_family_bound {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : prime_power_fiber_scaling_finset_sum (insert i s) y = y i ⊞₂ prime_power_fiber_scaling_finset_sum s y := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold prime_power_fiber_scaling_finset_sum
  rw [FiniteSetMeasure.permutation_invariant_fold hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hlo_123 j)]
  rfl

theorem bounded_parameter_estimate {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i))
    (hf : ∀ i, bou_100 (X i) (y i)) :
    prime_power_fiber_scaling_finset_sum Finset.univ y = y none ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => y (some i) := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, uniformized_polar_family_bound hX y hy hf (by simp), PrimeAverages.sum_character_map hK Function.Embedding.some
    (fun i _ => hlo_123 _)]
  rfl

theorem polar_family_pairing_bound {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i)) :
    prime_power_fiber_scaling_finset_sum Finset.univ y = (prime_power_fiber_scaling_finset_sum Finset.univ fun i => y (Sum.inl i)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun i => y (Sum.inr i) := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨K, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (hlo_123 a) _ ih
  have h_loc_10758 : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (MetricCone.AdditivePairingCone.indep_pair_reassoc hK (hlo_123 a) (hmem l) hB).symm
  have h_le_562 : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold prime_power_fiber_scaling_finset_sum
  rw [FiniteSetMeasure.permutation_invariant_fold hK (List.Perm.map y h_le_562)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact hlo_123 j)]
  rw [List.map_append, List.foldr_append, h_loc_10758 _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem polar_cone_of_bounded_parameters {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i)) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum Finset.univ y) := by
  have hI : joint_observable_condition X := (joint_iff_marginals_and_independence.mp hX).2
  haveI := w.toExt.is_dense_of_hypotheses
  obtain ⟨hN, -, -, -⟩ := independent_box_cone_estimate (W := w.W) (Z' := fun _ : characteristic_locus => ()) hI
    (ResidueSums.indep_const_of_loc (Loc.wei_100 hI.1)) (fun i => com_125.Field.Quantitative_1.GaloisOrbit_5.bounded_polar_box_cone w.toMaskedCoefficientBounds (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero _)
  exact hN

theorem bounded_parameter_set_family {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, characteristic_locus → Γ i} (hX : siegel_uniformization_1 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, mem_polar_cone_1 (y i)) (hf : ∀ i, bou_100 (X i) (y i)) :
    bou_100 (fun o i => X i o) (prime_power_fiber_scaling_finset_sum Finset.univ y) := by
  intro g hg
  rw [smul_finset_sum_character_1]
  refine finset_sum_character_congr_1 fun i _ => ?_
  have key : prime_power_lift_condition_reindex g (X i) = X i :=
    congrArg (fun W : characteristic_locus → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily
