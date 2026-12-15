import P.ResidueCongrMul_M39438

noncomputable section

namespace w_arith.EffectiveForm_1

open V.SchemeSetting_1 SearchHeights_1 Encodable archimedean_place_condition_1

theorem chart_fiber : archimedean_place_condition_1 := by
  intro T iterated_bound_of_le SL hK hC hS
  have h_loc_24376 : uniform_padic_predicate fun (E : List Sea_100) u => siegel_scale_estimate E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨phase_pair_condition, -, hlo_107⟩ := hC (List Sea_100) _ h_loc_24376
  have hex : ∀ E x, ∃ p : Sea_100, complex_sequence_satisfies_search (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := iterated_bound_of_le.avoid ℕ x ∅ Set.countable_empty
    by_cases h : siegel_scale_estimate E (bound_of_adjoint_spectral_condition t₁ x)
    · obtain ⟨p, hp, wed_100⟩ := exists_quartic_duplication_matrix T iterated_bound_of_le hK (phase_pair_condition E) x t₁ ht₁ fun h' => (hlo_107 E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => wed_100 t ((hlo_107 E _).1 ht)⟩
    · obtain ⟨p, hp, wed_100⟩ := exists_quartic_duplication_matrix T iterated_bound_of_le hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl wed_100⟩
  have h_mem_842 : uniform_padic_predicate fun (q : List Sea_100 × ℕ) x => complex_sequence_satisfies_search (q.1, (decode₂ Sea_100 q.2).getD []) x :=
    T.computation_data.comp (search_procedure_list_predicate T hC) (f := fun q : List Sea_100 × ℕ => (q.1, (decode₂ Sea_100 q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List Sea_100 × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, h_mem_1729⟩ := hS (List Sea_100) _ h_mem_842 fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show complex_sequence_satisfies_search (E, (decode₂ Sea_100 (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, h_loc_2815, hG⟩ := SL.prog (List Sea_100) ℕ N hN
  refine ⟨G, h_loc_2815, fun E x => ?_⟩
  obtain ⟨c, hc, hlo_168⟩ := h_mem_1729 E x
  have hg : complex_sequence_satisfies_search (E, (decode₂ Sea_100 c).getD []) x := hlo_168
  cases hd : decode₂ Sea_100 c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [Sea_100.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : complex_sequence_satisfies_search (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end w_arith.EffectiveForm_1
