import P.MemMovedSetIff_M46157

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def place_of_cut_out {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F) (x : Place_1 Ω F) :
    Σ i, Place_1 L (S.combined_field_family C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.field_ring_property_of_local_comparison C h.choose ((C h.choose).τ x) else S.padic_complex_valuation_partial_deriv C (M.sp x)

def extended_local_parameter {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (E : Finset S.monodromy_comparison_condition) (C : E → CutOutInWeight_1 L Ω F) :
    (Σ i, Place_1 L (S.combined_field_family C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem adjoint_relation_injective (S : FiniteFieldFamily L) {β β' : S.monodromy_comparison_condition} (h : S.adj_100 β = S.adj_100 β') : β = β' := by
  rw [← S.pointwise_refl_eq_1 β, h, S.pointwise_refl_eq_1]

theorem finite_valuation_extension : local_place_condition := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have h_loc_7874 : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have h_loc_8599 : ∀ e : E, S.adj_100 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have exists_strip_exp_power : ∀ x (e : E) (β : S.monodromy_comparison_condition), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.adj_100 β = e.1 := by
    intro x e β h h'
    unfold AnalyticLocalSection.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.pointwise_refl_eq_1])
    · exact Or.inl (adjoint_relation_injective S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases exists_strip_exp_power x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (h_loc_8599 e')
  have h_loc_17348 : ∀ x (e : E), M.Over x e.1 → place_of_cut_out M E C x = S.field_ring_property_of_local_comparison C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold place_of_cut_out
    rw [dif_pos hh]
    rw [he]
  have h_exists_83 : ∀ x, (¬∃ e : E, M.Over x e.1) → place_of_cut_out M E C x = S.padic_complex_valuation_partial_deriv C (M.sp x) := by
    intro x h
    unfold place_of_cut_out
    rw [dif_neg h]
  have h_loc_905 : ∀ e : E, I.adj_100 (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1 := by
    intro e; rw [← I.head e, I.pointwise_refl_eq_1]
  have h_loc_12349 : ∀ e : E, I.adj_100 (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1) := by
    intro e; rw [← I.tail e, I.pointwise_refl_eq_1]
  have cases : ∀ β' : Σ i, Place_1 L (S.combined_field_family C i), (∃ β, β' = S.padic_complex_valuation_partial_deriv C β) ∨ ∃ e l, β' = S.field_ring_property_of_local_comparison C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [FiniteFieldFamily.field_ring_property_of_local_comparison, hl]⟩
  have h_loc_20696 : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨place_of_cut_out M E C, extended_local_parameter M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show place_of_cut_out M E C x = S.padic_complex_valuation_partial_deriv C β ∨ place_of_cut_out M E C x = I.adj_100 (S.padic_complex_valuation_partial_deriv C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [h_loc_17348 x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (partial_index_ne_comparison_index S E C _ _ _)
        · exact absurd h2.symm (partial_index_ne_comparison_index S E C _ _ _)
      · intro h2
        rcases exists_strip_exp_power x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [h_exists_83 x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (partial_deriv_bound_injective S E C h2)
        · exact Or.inr (partial_deriv_bound_injective S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show place_of_cut_out M E C x = S.field_ring_property_of_local_comparison C e l ∨ place_of_cut_out M E C x = I.adj_100 (S.field_ring_property_of_local_comparison C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hx
      rw [h_loc_17348 x e' lie_bracket_eq_zero_of_ne]
      constructor
      · intro h2
        have main : S.field_ring_property_of_local_comparison C e' ((C e').τ x) = S.field_ring_property_of_local_comparison C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := field_label_injective S E C h3
          exact ⟨lie_bracket_eq_zero_of_ne, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases h_loc_20696 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_loc_905] at h2; exact absurd h2.symm (partial_index_ne_comparison_index S E C _ _ _)
          · rw [h_loc_12349] at h2; exact absurd h2.symm (partial_index_ne_comparison_index S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e lie_bracket_eq_zero_of_ne h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [h_exists_83 x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact partial_index_ne_comparison_index S E C _ _ _ h2
        · rcases h_loc_20696 l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [h_loc_905] at h2
            exact hx ⟨e, Or.inl (partial_deriv_bound_injective S E C h2)⟩
          · rw [h_loc_12349] at h2
            exact hx ⟨e, Or.inr (partial_deriv_bound_injective S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact partial_index_ne_comparison_index S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_loc_7874 e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      h_loc_7874 e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (mem_moved_set_iff I.induced_field_family _).trans ?_
    show I.adj_100 (S.padic_complex_valuation_partial_deriv C β) ≠ S.padic_complex_valuation_partial_deriv C β ↔ _
    rw [mem_moved_set_iff]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [mem_moved_set_iff] at this
      exact ⟨fun _ => this, fun _ h2 => partial_index_ne_comparison_index S E C _ _ _ h2.symm⟩
    · by_cases h' : S.adj_100 β ∈ E
      · have t := I.tail ⟨S.adj_100 β, h'⟩
        simp only [S.pointwise_refl_eq_1] at t
        rw [t]
        have := (hE _ h').1
        rw [mem_moved_set_iff, S.pointwise_refl_eq_1] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => partial_index_ne_comparison_index S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (partial_deriv_bound_injective S E C h3)⟩
  ·
    intro e l
    refine (mem_moved_set_iff I.induced_field_family _).trans ?_
    show I.adj_100 (S.field_ring_property_of_local_comparison C e l) ≠ S.field_ring_property_of_local_comparison C e l ↔ _
    rcases h_loc_20696 l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [h_loc_905]
      simp only [true_or, iff_true]
      exact partial_index_ne_comparison_index S E C _ _ _
    · rw [h_loc_12349]
      simp only [or_true, iff_true]
      exact partial_index_ne_comparison_index S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
