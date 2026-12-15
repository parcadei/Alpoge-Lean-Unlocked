module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
open w_arith.V.EffectiveForm_1

theorem is_transcendence_basis_over_rat {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace IntermediateFieldFinset

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def sum_index_set (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem image_sum_index_set (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' sum_index_set A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [sum_index_set, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem algebraic_independent_sum_elim_2 (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → sum_index_set A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end IntermediateFieldFinset

open IntermediateFieldFinset in
theorem exists_transcendence_basis_exchange {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, h_arg_1087⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [sum_index_set, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have h_le_8091 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set A ∅) := (Finset.mem_filter.1 hA).2
  have h_loc_7901 : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' sum_index_set A ∅ := by
      rw [image_sum_index_set]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra trace_bound_of_entry_bounds
      have h_mem_1598 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set (insert j A) ∅) := by
        have : sum_index_set (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (sum_index_set A ∅) := by
          simp [sum_index_set, Set.image_insert_eq]
        rw [this]
        exact h_le_8091.insert (by rw [← hr]; exact trace_bound_of_entry_bounds)
      have := h_arg_1087 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mem_1598⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', h_arg_5233, h_arg_7399⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, h_le_8091⟩⟩
  obtain ⟨h_loc_23567, h_arg_6522⟩ := Finset.mem_filter.1 h_arg_5233
  rw [Finset.mem_powerset] at h_loc_23567
  have hB := algebraic_independent_sum_elim_2 Y ξ A T' h_arg_6522
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases h_loc_10537 : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, h_loc_10537⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra trace_bound_of_entry_bounds
      have h_mem_1598 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_index_set A (insert t T')) := by
        have : sum_index_set A (insert t T') = insert (Sum.inr t) (sum_index_set A T') := by
          simp [sum_index_set, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact h_arg_6522.insert (by rw [image_sum_index_set]; exact trace_bound_of_entry_bounds)
      have := h_arg_7399 (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht h_loc_23567), h_mem_1598⟩)
      rw [Finset.card_insert_of_notMem h_loc_10537] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', h_loc_23567, hcard, hbasis, h_loc_7901⟩

end Corollaries_1.LogCotangent_1.growth_duality_valuation_bound
