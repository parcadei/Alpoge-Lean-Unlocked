module
public import P.WeightedFiltrationOfAbsoluteValue_M16056

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open IntermediateField

namespace tangent_minor_condition
section Kernel
variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def derivation_constants_2 (D : Derivation k L L) : IntermediateField k L where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq]
    exact D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

private theorem derivation_zero_on_adjoin (D : Derivation k L L) {S : Set L} (hS : ∀ s ∈ S, D s = 0)
    {u : L}
    (hu : u ∈ adjoin k S) : D u = 0 :=
  (adjoin_le_iff.mpr (fun s hs => hS s hs) : adjoin k S ≤ derivation_constants_2 D) hu

end Kernel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {M : Type}
  [DecidableEq M]
  (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M))

private theorem partial_eq_zero_of_other_index {i i' : M} (h : i' ≠ i) {u : P.L}
    (hu : u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl))) : P.pd (.inr i') u = 0 := by
  refine derivation_zero_on_adjoin (P.pd (.inr i')) ?_ hu
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_range] at hs
  obtain ⟨p, hp, f, rfl⟩ := hs
  have eva_108 : (Sum.inr i' : 𝓑.sta_100 ⊕ M) ≠ p := by
    rcases hp with rfl | ⟨a, rfl⟩
    · simpa using h
    · simp
  simp only [P.partial_coordinate, eva_108, ↓reduceIte]

open Classical in
private def theta_coordinate_products [Fintype M] (r : M → ℕ) (h_arg_1553 : M → Finset P.L) (h_loc_11587 : Finset K)
    (R : M → Finset P.L) (i : M) :
    Finset P.L :=
  h_arg_1553 i ∪ h_loc_11587.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ∪
    (Finset.univ.filter fun l => r l < r i).image
      (fun l => P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∪ R i

open Classical in
private theorem generators_subset_theta_coordinates [Fintype M] (r : M → ℕ) (h_arg_1553 : M → Finset P.L) (h_loc_11587 : Finset K)
    (R : M → Finset P.L) (i : M) :
    h_arg_1553 i ∪ h_loc_11587.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ theta_coordinate_products P r h_arg_1553 h_loc_11587 R i :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

open Classical in
private theorem difference_mem_theta_coordinates [Fintype M] (r : M → ℕ) (h_arg_1553 : M → Finset P.L) (h_loc_11587 : Finset K)
    (R : M → Finset P.L)
    {i l : M} (h : r l < r i) : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ theta_coordinate_products P r h_arg_1553 h_loc_11587 R i := by
  unfold theta_coordinate_products
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨l, by simpa using h, rfl⟩

open Classical in
private theorem mem_theta_coordinate_products [Fintype M] (r : M → ℕ) (h_arg_1553 : M → Finset P.L) (h_loc_11587 : Finset K)
    (R : M → Finset P.L)
    {i : M} {u : P.L} (h : u ∈ R i) : u ∈ theta_coordinate_products P r h_arg_1553 h_loc_11587 R i :=
  Finset.mem_union_right _ h

open Classical in
private theorem mem_theta_coordinates_cases [Fintype M] (r : M → ℕ) (h_arg_1553 : M → Finset P.L) (h_loc_11587 : Finset K)
    (R : M → Finset P.L) {i : M} {u : P.L} (hu : u ∈ theta_coordinate_products P r h_arg_1553 h_loc_11587 R i) :
    u ∈ h_arg_1553 i ∨ (∃ f ∈ h_loc_11587, u = P.x (.inr i) f) ∨
      (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
  simp only [theta_coordinate_products, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, fun h => by subst h; exact lt_irrefl _ hl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr hu))

open Classical in
private theorem coordinate_generators_derivative_ne_zero [Fintype M] (r : M → ℕ) (hr : Function.Injective r)
    (h_arg_1553 : M → Finset P.L)
    (h_loc_11587 : Finset K) (R : M → Finset P.L)
    (hc : ∀ i, ∀ u ∈ h_arg_1553 i, u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0)
    (h₀ : ∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0)
    (hR : ∀ i, ∀ u ∈ R i, P.pd (.inr i) u ≠ 0 ∧ ∀ i', r i < r i' → P.pd (.inr i') u = 0) :
    derivation_finset_family_compatibility (P.pd ∘ Sum.inr) (theta_coordinate_products P r h_arg_1553 h_loc_11587 R) := by
  refine ⟨r, hr, fun i u hu => ?_⟩
  simp only [Function.comp_apply]
  simp only [theta_coordinate_products, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ((hu | ⟨f, hf, rfl⟩) | ⟨l, hl, rfl⟩) | hu
  · refine ⟨(hc i u hu).2, fun i' hi' => partial_eq_zero_of_other_index P ?_ (hc i u hu).1⟩
    rintro rfl
    exact lt_irrefl _ hi'
  · refine ⟨?_, fun i' hi' => ?_⟩
    · simp only [P.partial_coordinate, ↓reduceIte]
      intro h
      exact h₀ f hf ((P.x (.inr i)).injective (h.trans (map_zero _).symm))
    · have eva_108 : (Sum.inr i' : 𝓑.sta_100 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      simp only [P.partial_coordinate, eva_108, ↓reduceIte]
  · have hli : (Sum.inr i : 𝓑.sta_100 ⊕ M) ≠ .inr l := by
      rintro ⟨⟩
      exact lt_irrefl _ hl
    refine ⟨?_, fun i' hi' => ?_⟩
    · simp [P.partial_coordinate, hli, 𝓑.derivation_eq]
    · have h1 : (Sum.inr i' : 𝓑.sta_100 ⊕ M) ≠ .inr i := by
        rintro ⟨⟩
        exact lt_irrefl _ hi'
      have h2 : (Sum.inr i' : 𝓑.sta_100 ⊕ M) ≠ .inr l := by
        rintro ⟨⟩
        exact lt_irrefl _ (hl.trans hi')
      simp only [map_sub, P.partial_coordinate, h1, h2, ↓reduceIte, sub_zero]
  · exact hR i u hu

section Order
variable {N : Type} [Fintype N]

open Classical in
private def first_order_pair_hom (A : Set N) (x : N) : ℕ :=
  if x ∈ A then Fintype.equivFin N x else Fintype.card N + Fintype.equivFin N x

open Classical in
private theorem first_order_pair_hom_injective (A : Set N) : Function.Injective (first_order_pair_hom A) := by
  intro x y h
  have hx := (Fintype.equivFin N x).isLt
  have hy := (Fintype.equivFin N y).isLt
  apply (Fintype.equivFin N).injective
  apply Fin.ext
  unfold first_order_pair_hom at h
  split_ifs at h <;> omega

open Classical in
private theorem first_order_pair_hom_lt (A : Set N) {x y : N} (hx : x ∈ A) (hy : y ∉ A) :
    first_order_pair_hom A x < first_order_pair_hom A y := by
  have := (Fintype.equivFin N x).isLt
  simp only [first_order_pair_hom, hx, hy, ↓reduceIte]
  omega

open Classical in
private theorem pair_index_lt_twice_card (A : Set N) (x : N) : first_order_pair_hom A x < 2 * Fintype.card N := by
  have := (Fintype.equivFin N x).isLt
  unfold first_order_pair_hom
  split_ifs <;> omega

end Order

end tangent_minor_condition

open Classical tangent_minor_condition in
theorem tangent_minor_property : tangent_minor_condition := by
  intro h_mem_389 k K _ _ _ _ hK 𝓑 _ M _ _ P j o a₀ a₁ ho ha h_arg_1553 h_loc_11587 h_loc_24292 hc h₀ h₁
  have h₀₁ : ∀ u ∈ h_loc_11587 ∪ h_loc_24292, 𝓑.D u ≠ 0 := fun u hu => (Finset.mem_union.mp hu).elim (h₀ u) (h₁ u)
  have hgen := (h_mem_389 k K hK 𝓑 M P j).2 o ho a₀ a₁ ha
  let r : M → ℕ := first_order_pair_hom (insert o (Set.range j))
  have hr : Function.Injective r := first_order_pair_hom_injective _
  let r' : M → ℕ := fun x => 2 * Fintype.card M - r x
  have h_iff_31 : ∀ x y, r' x < r' y ↔ r y < r x := by
    intro x y
    have hx : r x < 2 * Fintype.card M := pair_index_lt_twice_card _ x
    have hy : r y < 2 * Fintype.card M := pair_index_lt_twice_card _ y
    simp only [r']
    omega
  have hr' : Function.Injective r' := by
    intro x y h
    apply hr
    have h1 := (h_iff_31 x y).not.mp (by omega)
    have h2 := (h_iff_31 y x).not.mp (by omega)
    omega
  let R : M → Finset P.L := fun i => if i ∈ insert o (Set.range j) then ∅ else {tangent_minor_cross_identity P j o a₀ a₁ i}
  refine ⟨theta_coordinate_products P r h_arg_1553 (h_loc_11587 ∪ h_loc_24292) R, theta_coordinate_products P r' h_arg_1553 (h_loc_11587 ∪ h_loc_24292) fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine coordinate_generators_derivative_ne_zero P r hr h_arg_1553 _ R hc h₀₁ fun i u hu => ?_
    by_cases hi : i ∈ insert o (Set.range j)
    · simp only [R, hi, ↓reduceIte] at hu
      simp at hu
    simp only [R, hi, ↓reduceIte, Finset.mem_singleton] at hu
    subst hu
    refine ⟨fun h => (hgen i hi).1 ?_, fun i' hi' => ?_⟩
    · rw [Corollaries_1.Curves_1.finsum_over_fiber_eq_base_add_ite, h, zero_div]
    · have h_loc_4732 : i' ∉ insert o (Set.range j) := fun h =>
        lt_asymm hi' (first_order_pair_hom_lt _ h hi)
      exact (hgen i hi).2 i' h_loc_4732 (by rintro rfl; exact lt_irrefl _ hi')
  · exact coordinate_generators_derivative_ne_zero P r' hr' h_arg_1553 _ _ hc h₀₁ fun i u hu => by simp at hu
  · exact fun i => Finset.subset_inter (generators_subset_theta_coordinates P r h_arg_1553 _ R i) (generators_subset_theta_coordinates P r' h_arg_1553 _ _ i)
  · intro i l hli
    rcases lt_or_gt_of_ne (hr.ne hli) with h | h
    · exact Finset.mem_union_left _ (difference_mem_theta_coordinates P r h_arg_1553 _ R h)
    · exact Finset.mem_union_right _ (difference_mem_theta_coordinates P r' h_arg_1553 _ _ ((h_iff_31 l i).mpr h))
  · intro i hi
    exact mem_theta_coordinate_products P r h_arg_1553 _ R (by simp only [R, hi, ↓reduceIte, Finset.mem_singleton])
  · intro i u hu
    have hcases : u ∈ h_arg_1553 i ∨ (∃ f ∈ h_loc_11587 ∪ h_loc_24292, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨ u ∈ R i := by
      rcases Finset.mem_union.mp hu with hu | hu
      · exact mem_theta_coordinates_cases P r h_arg_1553 _ R hu
      · rcases mem_theta_coordinates_cases P r' h_arg_1553 _ _ hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
    rcases hcases with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_cases hi : i ∈ insert o (Set.range j)
      · simp only [R, hi, ↓reduceIte] at h
        simp at h
      · exact ⟨hi, by simpa only [R, hi, ↓reduceIte, Finset.mem_singleton] using h⟩

end Corollaries_1.Curves_1

