module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.DisjointAverageNormDistBounds_M28661
public import P.FinsetSumCharacterCongr_M81169
public import P.MatrixFamilyPairingComm_M10674
public import P.FinsetSumMem_M44888

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies
open Ari_102 MetricCone Had_100 Ari_102.PrimeLocalAnalysis

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X}

theorem sum_character_option (h : AdditivePairingCone K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u none ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, uniformized_polar_family_bound h hn (fun i _ => hu i),
    PrimeAverages.sum_character_map h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem sum_option_option (h : AdditivePairingCone K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u none ⊞₂ u (some none) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ fun z => u (some (some z)) := by
  rw [sum_character_option h u hu, sum_character_option h (fun a => u (some a)) (fun a => hu _),
    AdditivePairingCone.indep_pair_reassoc h (hu _) (hu _) (com_125.finset_sum_mem h _ fun i _ => hu _)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasureFamilies

end
