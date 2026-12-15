module
public import P.DistMidpointLe_M96460
public import P.LocalComponentLifting_M51577
public import P.MapFinsetSum_M10057
public import P.FinsetSumCharacterCongr_M81169

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {𝒦 : Set X}

theorem cone_add_assoc (h : AdditivePairingCone 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := PrimeAverages.cone_sum_compatibility h hy hz hx h.zero
  rw [box_zero_eq_top, box_zero_eq_top] at h1
  rw [binary_sum_comm x (y ⊞₂ z), h1, binary_sum_comm y x]

theorem sum_mem_pairing_cone (h : AdditivePairingCone 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum s u ∈ 𝒦 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem character_sum_union (h : AdditivePairingCone 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : prime_power_fiber_scaling_finset_sum (s ∪ t) u = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, uniformized_polar_family_bound h hat (fun i _ => hu i), uniformized_polar_family_bound h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact cone_add_assoc h (hu a) (sum_mem_pairing_cone h s hu) (sum_mem_pairing_cone h t hu)

theorem sum_character_split (h : AdditivePairingCone 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ (fun α => u (Sum.inl α)) ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, character_sum_union h hd hu, PrimeAverages.sum_character_map h _ (fun i _ => hu _),
    PrimeAverages.sum_character_map h _ (fun i _ => hu _)]
  rfl

end Flat

end com_125
