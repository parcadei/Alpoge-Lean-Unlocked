module
public import P.BoxPlaceTest_M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
private theorem entropy_const {Γ : Type} (c₀ : Γ) : H (fun _ : characteristic_locus => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [probability_eq_one_of_forall (fun _ => hc)]
    simp
  · rw [measure_eq_zero_of_forall_not (fun _ => hc)]
    simp

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels in
theorem entropy_joint_le_sum {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → characteristic_locus → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.wei_100 h
  let M : Finset ι → characteristic_locus → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, entropy_const]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h_loc_24996 : observable_relation (M (insert i s)) (exi_114 (M s) (Λ i)) := by
        intro ω ω' h_loc_17030
        simp only [exi_114, Prod.mk.injEq] at h_loc_17030
        obtain ⟨h1, h2⟩ := h_loc_17030
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (exi_114 (M s) (Λ i)) := entropy_le_of_observable (Loc.exi_114 (hM s) (h i)) h_loc_24996
        _ ≤ H (M s) + H (Λ i) := joint_entropy_le_add (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have h_loc_24996 : observable_relation (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' h_loc_17030
    funext i
    have := congrFun h_loc_17030 i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := entropy_le_of_observable (hM _) h_loc_24996
    _ ≤ ∑ i, H (Λ i) := key _

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1
