import P.GradedOperatorExpansion_M36065

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def reindex_places (S : FiniteFieldFamily L) (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F) :
    (Σ i, Place_1 L (S.combined_field_family C i)) → Σ i, Place_1 L (S.combined_field_family C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ E then S.field_ring_property_of_local_comparison C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.adj_100 ⟨i, P⟩ ∈ E then S.field_ring_property_of_local_comparison C ⟨S.adj_100 ⟨i, P⟩, h'⟩ (some 0)
    else S.padic_complex_valuation_partial_deriv C (S.adj_100 ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.padic_complex_valuation_partial_deriv C e.1
    else if P = (C e).pt (some 0) then S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)
    else ⟨.inr e, P⟩

section
variable (S : FiniteFieldFamily L) (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F)

theorem partial_derivative_bound_cases (β : S.monodromy_comparison_condition) : reindex_places S E C (S.padic_complex_valuation_partial_deriv C β) =
    if h : β ∈ E then S.field_ring_property_of_local_comparison C ⟨β, h⟩ none
    else if h' : S.adj_100 β ∈ E then S.field_ring_property_of_local_comparison C ⟨S.adj_100 β, h'⟩ (some 0)
    else S.padic_complex_valuation_partial_deriv C (S.adj_100 β) := rfl

theorem adjoint_relation_cases (e : E) (l : Option L) : reindex_places S E C (S.field_ring_property_of_local_comparison C e l) =
    if (C e).pt l = (C e).pt none then S.padic_complex_valuation_partial_deriv C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)
    else S.field_ring_property_of_local_comparison C e l := rfl

def original_index_option : (Σ i, Place_1 L (S.combined_field_family C i)) → Option S.monodromy_comparison_condition
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def edge_place_of_component : (Σ i, Place_1 L (S.combined_field_family C i)) → Option (Σ e : E, Place_1 L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem partial_deriv_bound_injective {β β' : S.monodromy_comparison_condition} (h : S.padic_complex_valuation_partial_deriv C β = S.padic_complex_valuation_partial_deriv C β') : β = β' := by
  have := congrArg (original_index_option S E C) h
  simpa [original_index_option, FiniteFieldFamily.padic_complex_valuation_partial_deriv] using this

theorem field_label_injective {e e' : E} {l l' : Option L} (h : S.field_ring_property_of_local_comparison C e l = S.field_ring_property_of_local_comparison C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (edge_place_of_component S E C) h
  simp only [edge_place_of_component, FiniteFieldFamily.field_ring_property_of_local_comparison, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem partial_index_ne_comparison_index (β : S.monodromy_comparison_condition) (e : E) (l : Option L) : S.padic_complex_valuation_partial_deriv C β ≠ S.field_ring_property_of_local_comparison C e l := by
  intro h
  have := congrArg (original_index_option S E C) h
  simp [original_index_option, FiniteFieldFamily.padic_complex_valuation_partial_deriv, FiniteFieldFamily.field_ring_property_of_local_comparison] at this

theorem partial_deriv_bound_index (β : S.monodromy_comparison_condition) : (S.padic_complex_valuation_partial_deriv C β).1 = .inl β.1 := rfl
theorem extended_index_fst (e : E) (l : Option L) : (S.field_ring_property_of_local_comparison C e l).1 = .inr e := rfl

end

theorem mem_moved_set_iff (S : FiniteFieldFamily L) (β : S.monodromy_comparison_condition) : β ∈ S.filtration_data_of_injective_cast ↔ S.adj_100 β ≠ β := by
  simp [FiniteFieldFamily.filtration_data_of_injective_cast]

theorem finite_field_valuation_bound : generic_place_condition := by
  intro L Ω F _ _ _ _ S E C hE
  have h_loc_7874 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have form_nonneg_of_mem : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using h_loc_7874 e h
  have h_loc_8599 : ∀ e : E, S.adj_100 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_loc_4453 : ∀ e : E, reindex_places S E C (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1 := by
    intro e; rw [adjoint_relation_cases]; simp
  have h_lt_747 : ∀ e : E, reindex_places S E C (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1) := by
    intro e; rw [adjoint_relation_cases]; simp [form_nonneg_of_mem e]
  have h_loc_24532 : ∀ (e : E) l, l ≠ 0 → reindex_places S E C (S.field_ring_property_of_local_comparison C e (some l)) = S.field_ring_property_of_local_comparison C e (some l) := by
    intro e l hl; rw [adjoint_relation_cases]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_loc_7874 e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using h_loc_7874 e h)
    simp [h1, h2]
  have h_loc_3546 : ∀ β (h : β ∈ E), reindex_places S E C (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C ⟨β, h⟩ none := by
    intro β h; rw [partial_derivative_bound_cases]; simp [h]
  have h_loc_21543 : ∀ β, β ∉ E → ∀ h' : S.adj_100 β ∈ E, reindex_places S E C (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C ⟨S.adj_100 β, h'⟩ (some 0) := by
    intro β h h'; rw [partial_derivative_bound_cases]; simp [h, h']
  have h_loc_18183 : ∀ β, β ∉ E → S.adj_100 β ∉ E → reindex_places S E C (S.padic_complex_valuation_partial_deriv C β) = S.padic_complex_valuation_partial_deriv C (S.adj_100 β) := by
    intro β h h'; rw [partial_derivative_bound_cases]; simp [h, h']
  have cases : ∀ β' : Σ i, Place_1 L (S.combined_field_family C i), (∃ β, β' = S.padic_complex_valuation_partial_deriv C β) ∨ ∃ e l, β' = S.field_ring_property_of_local_comparison C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [FiniteFieldFamily.field_ring_property_of_local_comparison, hl]⟩
  have h_loc_20696 : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨reindex_places S E C, ?_, ?_, ?_, h_loc_18183, fun e => h_loc_3546 e.1 e.2, ?_, h_loc_24532⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_loc_3546 β h, h_loc_4453]
      · by_cases h' : S.adj_100 β ∈ E
        · rw [h_loc_21543 β h h', h_lt_747, S.pointwise_refl_eq_1]
        · rw [h_loc_18183 β h h', h_loc_18183 _ h' (by rwa [S.pointwise_refl_eq_1]), S.pointwise_refl_eq_1]
    · rcases h_loc_20696 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_loc_4453, h_loc_3546 e.1 e.2]
      · rw [h_lt_747, h_loc_21543 _ (h_loc_8599 e) (by rw [S.pointwise_refl_eq_1]; exact e.2)]
        simp only [S.pointwise_refl_eq_1]
      · rw [h_loc_24532 e l' hl, h_loc_24532 e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.padic_complex_valuation_partial_deriv C)).union
      (Set.finite_range fun p : E × Bool => S.field_ring_property_of_local_comparison C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.adj_100 β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [h_loc_18183 β h (by rwa [hb]), hb])
    · right
      rcases h_loc_20696 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (h_loc_24532 e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [h_loc_3546 β h, extended_index_fst, partial_deriv_bound_index]; simp
      · by_cases h' : S.adj_100 β ∈ E
        · rw [h_loc_21543 β h h', extended_index_fst, partial_deriv_bound_index]; simp
        · rw [h_loc_18183 β h h'] at hβ' ⊢
          rw [partial_deriv_bound_index, partial_deriv_bound_index]
          have hb : S.adj_100 β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases h_loc_20696 e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_loc_4453, extended_index_fst, partial_deriv_bound_index]; simp
      · rw [h_lt_747, extended_index_fst, partial_deriv_bound_index]; simp
      · exact (hβ' (h_loc_24532 e l' hl)).elim
  · intro e
    have := h_loc_21543 (S.adj_100 e.1) (h_loc_8599 e) (by rw [S.pointwise_refl_eq_1]; exact e.2)
    rw [this]
    simp only [S.pointwise_refl_eq_1]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
