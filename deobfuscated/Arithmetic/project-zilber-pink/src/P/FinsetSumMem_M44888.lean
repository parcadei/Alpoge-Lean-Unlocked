module

public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {K : Set X}

theorem finset_sum_mem (h : AdditivePairingCone K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    prime_power_fiber_scaling_finset_sum s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro dependent_of_height_axioms
      exact h.box _ (dependent_of_height_axioms a (List.mem_cons_self ..)) _ (ih fun x hx => dependent_of_height_axioms x (List.mem_cons_of_mem _ hx))
  unfold prime_power_fiber_scaling_finset_sum
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem sum_empty_eq_zero {σ : Type} (u : σ → X) : prime_power_fiber_scaling_finset_sum (∅ : Finset σ) u = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  simp

theorem finset_sum_character_union (h : AdditivePairingCone K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : prime_power_fiber_scaling_finset_sum (s ∪ s') u = prime_power_fiber_scaling_finset_sum s u ⊞₂ prime_power_fiber_scaling_finset_sum s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, sum_empty_eq_zero, zero_box_add_1]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have fderiv_coordinate_change : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact fderiv_coordinate_change hm
    rw [Finset.insert_union, uniformized_polar_family_bound h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', uniformized_polar_family_bound h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : prime_power_fiber_scaling_finset_sum s u ∈ K := finset_sum_mem h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : prime_power_fiber_scaling_finset_sum s' u ∈ K := finset_sum_mem h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.indep_pair_reassoc hua hs hs').symm

theorem finset_sum_character_map (h : AdditivePairingCone K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : prime_power_fiber_scaling_finset_sum (s.map e) u = prime_power_fiber_scaling_finset_sum s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, sum_empty_eq_zero, sum_empty_eq_zero]
  | @insert a s ha ih =>
    have h_loc_7203 : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, uniformized_polar_family_bound h h_loc_7203 (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      uniformized_polar_family_bound h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem sum_character_prod_univ_right (h : AdditivePairingCone K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, prime_power_fiber_scaling_finset_sum (Finset.univ ×ˢ t) u = prime_power_fiber_scaling_finset_sum t fun i => prime_power_fiber_scaling_finset_sum Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, sum_empty_eq_zero, sum_empty_eq_zero]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, finset_sum_character_union h hd (fun k _ => hu k), ih, Finset.product_singleton, finset_sum_character_map h _ _ (fun k _ => hu k),
        uniformized_polar_family_bound h hi (fun j _ => finset_sum_mem h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end com_125
