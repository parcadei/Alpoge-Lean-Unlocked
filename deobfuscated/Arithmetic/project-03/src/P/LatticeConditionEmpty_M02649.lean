module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private theorem coset_union_condition {k : ℕ} {ι : Type} [Finite ι] (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : lattice_set_condition {x | ∃ l, x - c l ∈ H l} := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, H ∘ e.symm, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨e.symm l, hl⟩

private theorem lattice_condition_empty {k : ℕ} : lattice_set_condition (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem coset_is_semilinear {k : ℕ} (c : Fin k → ℤ) (H : AddSubgroup (Fin k → ℤ)) :
    lattice_set_condition {x | x - c ∈ H} :=
  ⟨1, fun _ => c, fun _ => H, by ext x; simp⟩

private theorem semilinear_finite_union {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, lattice_set_condition (E i)) : lattice_set_condition (⋃ i, E i) := by
  choose m c H h_loc_5482 using hE
  have hU : ⋃ i, E i = {x | ∃ p : (Σ i, Fin (m i)), x - c p.1 p.2 ∈ H p.1 p.2} := by
    ext x
    simp only [Set.mem_iUnion, h_loc_5482, Set.mem_ofPred_eq, Sigma.exists]
  rw [hU]
  exact coset_union_condition (fun p : (Σ i, Fin (m i)) => c p.1 p.2)
    (fun p : (Σ i, Fin (m i)) => H p.1 p.2)

private theorem coset_intersection_condition {k : ℕ} {ι : Type} (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : lattice_set_condition {x | ∀ i, x - c i ∈ H i} := by
  by_cases h : ∃ x₀, ∀ i, x₀ - c i ∈ H i
  · obtain ⟨x₀, hx₀⟩ := h
    have hC : {x | ∀ i, x - c i ∈ H i} = {x | x - x₀ ∈ ⨅ i, H i} := by
      ext x
      simp only [Set.mem_ofPred_eq, AddSubgroup.mem_iInf]
      refine forall_congr' fun i => ?_
      have hx : x - c i = (x - x₀) + (x₀ - c i) := by abel
      rw [hx]
      exact add_mem_cancel_right (hx₀ i)
    rw [hC]
    exact coset_is_semilinear x₀ _
  · have hC : {x | ∀ i, x - c i ∈ H i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [hC]
    exact lattice_condition_empty

private theorem condition_finite_intersection {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, lattice_set_condition (E i)) : lattice_set_condition (⋂ i, E i) := by
  choose m c H h_loc_5482 using hE
  have hI : ⋂ i, E i = ⋃ f : (∀ i, Fin (m i)), {x | ∀ i, x - c i (f i) ∈ H i (f i)} := by
    ext x
    simp only [Set.mem_iInter, h_loc_5482, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hI]
  exact semilinear_finite_union _ fun f => coset_intersection_condition _ _

private def multiplicative_relation_lattice {G : Type} [CommGroup G] {k m : ℕ} (γ : Fin m → Fin k → G) :
    AddSubgroup (Fin k → ℤ) where
  carrier := {n | ∀ l, ∏ i, γ l i ^ n i = 1}
  zero_mem' := by
    intro l
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro l
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha l, hb l, mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, ha l, inv_one]

private theorem mem_relation_group_iff {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (n : Fin k → ℤ) :
    n ∈ multiplicative_relation_lattice γ ↔ ∀ l, ∏ i, γ l i ^ n i = 1 :=
  Iff.rfl

private theorem multiplicative_solution_set_condition {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (c : Fin m → G) :
    lattice_set_condition {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} := by
  by_cases h : ∃ n₀ : Fin k → ℤ, ∀ l, ∏ i, γ l i ^ n₀ i = c l
  · obtain ⟨n₀, hn₀⟩ := h
    have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} =
        {n | n - n₀ ∈ multiplicative_relation_lattice γ} := by
      ext n
      simp only [Set.mem_ofPred_eq, mem_relation_group_iff]
      refine forall_congr' fun l => ?_
      simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hn₀ l,
        mul_inv_eq_one]
    rw [hC]
    exact coset_is_semilinear n₀ _
  · have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn => h ⟨n, hn⟩
    rw [hC]
    exact lattice_condition_empty

theorem group_relation_property : lattice_solution_set_closure := by
  unfold lattice_solution_set_closure
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k m γ c
    exact multiplicative_solution_set_condition γ c
  · intro k ι _ E hE
    exact semilinear_finite_union E hE
  · intro k ι _ E hE
    exact condition_finite_intersection E hE

end w_arith.Roth_1.Subspace_1
