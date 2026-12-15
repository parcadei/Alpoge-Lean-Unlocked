import P.MemMovedSetIff_M46157
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

theorem finsum_predicate_congr {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (f : α → ℤ) :
    ∑ᶠ (x) (_ : P x), f x = ∑ᶠ (x) (_ : Q x), f x := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem relative_valuation_estimate_of_local_condition : valuation_restriction_condition_84 := by
  intro G K hCS L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_loc_2340 h_arg_5704
  intro β' a e e' h1 h2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero, map_zero] at h1
    exact zero_ne_one h1
  have hg : ∀ i f, ∃ d, M.v i f = b.1 d := fun i => ((K.local_finite_submodule_condition L Ω F t hB X b).2 S M.toResidueValuationFamily hM.toCompatibleValuationReductions i).2.1
  have sc : ∀ i, ∃ d : Ω, M.v i (d • a) = 1 := fun i => by
    obtain ⟨d, -, hd⟩ := hM.toCompatibleValuationReductions.exists_period_endomorphism (hg i) ha0
    exact ⟨d, hd⟩
  have hsym : ∀ x (β'' : Σ i, Place_1 L (S.combined_field_family C i)),
      (M.section_of_specialization I sp p).Over x β'' ↔ (M.section_of_specialization I sp p).Over x (I.adj_100 β'') := by
    intro x β''
    constructor
    · rintro (h | h)
      · exact Or.inr (h.trans (I.pointwise_refl_eq_1 β'').symm)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (h.trans (I.pointwise_refl_eq_1 β''))
  have h_loc_15725 : ∀ β : S.monodromy_comparison_condition, S.adj_100 β ∈ S.filtration_data_of_injective_cast → β ∈ S.filtration_data_of_injective_cast := fun β hb =>
    (mem_moved_set_iff S β).2 (fun h3 => ((mem_moved_set_iff S _).1 hb) (by rw [S.pointwise_refl_eq_1, h3]))
  rcases h_arg_5704.cases β' with ⟨β, rfl⟩ | ⟨e0, l, rfl⟩
  · by_cases h : β ∈ E
    ·
      let e0 : E := ⟨β, h⟩
      have hk : I.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e0 none := I.head e0
      have hs : ∀ x, (M.section_of_specialization I sp p).Over x (S.padic_complex_valuation_partial_deriv C β) ↔ M.Over x β ∧ (C e0).τ x = none :=
        fun x => (hsym x _).trans (by rw [hk]; exact h_arg_5704.cut e0 none x)
      have hm : (C e0).m (e' • a) = 1 := by
        have h3 : (M.section_of_specialization I sp p).v (I.adj_100 (S.padic_complex_valuation_partial_deriv C β)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.adj_100 β).1
      have := hCS L Ω F t hB X b S M hM β (hE β h).1 (c β) (C e0) (h_loc_2340 e0) none a e' e d hm h1 hd
      have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e0 none := hk
      rw [key, finsum_predicate_congr hs]
      split_ifs with hc
      swap
      · exact absurd ((h_arg_5704.nodes.1 β).2 (hE β h).1) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero, add_comm]
      rfl
    · by_cases h' : S.adj_100 β ∈ E
      ·
        let e0 : E := ⟨S.adj_100 β, h'⟩
        have hk : I.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e0 (some 0) := by
          have t := I.tail e0
          simp only [e0, S.pointwise_refl_eq_1] at t
          exact t
        have hs : ∀ x, (M.section_of_specialization I sp p).Over x (S.padic_complex_valuation_partial_deriv C β) ↔ M.Over x (S.adj_100 β) ∧ (C e0).τ x = some 0 :=
          fun x => (hsym x _).trans (by rw [hk]; exact h_arg_5704.cut e0 (some 0) x)
        have hm : (C e0).m (e' • a) = 1 := by
          have h3 : (M.section_of_specialization I sp p).v (I.adj_100 (S.padic_complex_valuation_partial_deriv C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc (S.adj_100 β).1
        have h_loc_21736 : M.v (S.adj_100 (S.adj_100 β)).1 (e • a) = 1 := by rw [S.pointwise_refl_eq_1]; exact h1
        have := hCS L Ω F t hB X b S M hM (S.adj_100 β) (hE _ h').1 (c (S.adj_100 β)) (C e0) (h_loc_2340 e0) (some 0) a e' d e
          hm hd h_loc_21736
        have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e0 (some 0) := hk
        rw [key, finsum_predicate_congr hs]
        split_ifs with hc
        swap
        · exact absurd ((h_arg_5704.nodes.1 β).2 (h_loc_15725 β (hE _ h').1)) hc
        rw [this, if_neg (by simp), if_pos rfl, S.pointwise_refl_eq_1, add_zero, add_comm]
        rfl
      ·
        have hk := I.keep β h h'
        have h2' : M.v (S.adj_100 β).1 (e' • a) = 1 := by
          have h3 : (M.section_of_specialization I sp p).v (I.adj_100 (S.padic_complex_valuation_partial_deriv C β)).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        have := hM.slope β a e e' h1 h2'
        have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.padic_complex_valuation_partial_deriv C (S.adj_100 β) := hk
        rw [key, finsum_predicate_congr (h_arg_5704.keep β h h')]
        split_ifs with hc
        · rw [if_pos ((h_arg_5704.nodes.1 β).1 hc)] at this
          exact this
        · rw [if_neg (fun h3 => hc ((h_arg_5704.nodes.1 β).2 h3))] at this
          exact this
  ·
    rw [finsum_predicate_congr (h_arg_5704.cut e0 l)]
    rcases l with _ | l'
    · have hk : I.adj_100 (S.field_ring_property_of_local_comparison C e0 none) = S.padic_complex_valuation_partial_deriv C e0.1 := by rw [← I.head e0, I.pointwise_refl_eq_1]
      have h2' : M.v e0.1.1 (e' • a) = 1 := by
        have h3 : (M.section_of_specialization I sp p).v (I.adj_100 (S.field_ring_property_of_local_comparison C e0 none)).1 (e' • a) = 1 := h2
        rw [hk] at h3
        exact h3
      obtain ⟨d, hd⟩ := sc (S.adj_100 e0.1).1
      have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c             e0.1) (C e0) (h_loc_2340 e0) none a e e' d h1 h2' hd
      have key : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e0 none) = S.padic_complex_valuation_partial_deriv C e0.1 := hk
      rw [key]
      split_ifs with hc
      swap
      · exact absurd ((h_arg_5704.nodes.2 e0 none).2 (Or.inl rfl)) hc
      rw [this, if_pos rfl, if_neg (by simp), add_zero]
      rfl
    · by_cases hl : l' = 0
      · subst hl
        have hk : I.adj_100 (S.field_ring_property_of_local_comparison C e0 (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e0.1) := by rw [← I.tail e0, I.pointwise_refl_eq_1]
        have h2' : M.v (S.adj_100 e0.1).1 (e' • a) = 1 := by
          have h3 : (M.section_of_specialization I sp p).v (I.adj_100 (S.field_ring_property_of_local_comparison C e0 (some 0))).1 (e' • a) = 1 := h2
          rw [hk] at h3
          exact h3
        obtain ⟨d, hd⟩ := sc e0.1.1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_loc_2340 e0) (some 0) a e d e' h1 hd h2'
        have key : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e0 (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e0.1) := hk
        rw [key]
        split_ifs with hc
        swap
        · exact absurd ((h_arg_5704.nodes.2 e0 (some 0)).2 (Or.inr rfl)) hc
        rw [this, if_neg (by simp), if_pos rfl, add_zero]
        rfl
      · have hnn : S.field_ring_property_of_local_comparison C e0 (some l') ∉ I.induced_field_family.filtration_data_of_injective_cast := fun hn => by
          rcases (h_arg_5704.nodes.2 e0 (some l')).1 hn with h3 | h3 <;> simp_all
        obtain ⟨d, hd⟩ := sc e0.1.1
        obtain ⟨d', hd'⟩ := sc (S.adj_100 e0.1).1
        have := hCS L Ω F t hB X b S M hM e0.1 (hE _ e0.2).1 (c e0.1) (C e0) (h_loc_2340 e0) (some l') a e d d' h1 hd hd'
        split_ifs with hc
        · exact absurd hc hnn
        rw [this, if_neg (by simp), if_neg (by simpa using hl)]
        simp only [add_zero]
        rfl

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
