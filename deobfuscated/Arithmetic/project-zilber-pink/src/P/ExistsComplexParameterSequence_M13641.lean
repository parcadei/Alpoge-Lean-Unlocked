module
public import P.ExistsUniformTraceBound_M97165
public import P.BoundedAndZeroSmul_M44795
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Cone.arithmetic_chart_valuation_condition
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem exists_complex_parameter_sequence {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : characteristic_locus → Γ} (hE : siegel_uniformization_1 E) :
    ∃ adjoin_complex_parameters : ℕ → characteristic_locus → Γ, adjoin_complex_parameters 0 = E ∧ FiniteAverages.sequence_locus_condition adjoin_complex_parameters := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  have fr := fun I : Finset prime_measure_index => WeightFiltrationSplitting.exists_disjoint_uniformization_support Γ I
  choose F J hdisj hunif h_linIndep_45 using fr
  let acc : ℕ → Finset prime_measure_index := fun k => Nat.rec I₀ (fun _ A => A ∪ J A) k
  let adjoin_complex_parameters : ℕ → characteristic_locus → Γ := fun k => Nat.casesOn k E fun k => F (acc k)
  let Js : ℕ → Finset prime_measure_index := fun k => Nat.casesOn k I₀ fun k => J (acc k)
  have hsub : ∀ k, Js k ⊆ acc k := by
    intro k
    cases k with
    | zero => exact subset_rfl
    | succ k => exact Finset.subset_union_right
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k => Finset.subset_union_left
  have hlt : ∀ i j, i < j → Disjoint (Js i) (Js j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj (acc k))
  have hd : ∀ k, DependsOn (adjoin_complex_parameters k) {x | x ∈ Js k} := by
    intro k
    cases k with
    | zero => exact hI₀
    | succ k => exact h_linIndep_45 (acc k)
  have hu : ∀ k, siegel_uniformization_1 (adjoin_complex_parameters k) := by
    intro k
    cases k with
    | zero => exact hE
    | succ k => exact hunif (acc k)
  refine ⟨adjoin_complex_parameters, rfl, ?_⟩
  intro σ _ _ i
  refine joint_iff_marginals_and_independence.2 ⟨fun α => hu (i α),
    FiniteMeasureModels.independent_of_disjoint_dependencies (I := fun α => Js (i α)) (fun α => hd (i α)) ?_⟩
  intro α β hαβ
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  · exact hlt _ _ h
  · exact (hlt _ _ h).symm

end com_125.Cone.arithmetic_chart_valuation_condition
