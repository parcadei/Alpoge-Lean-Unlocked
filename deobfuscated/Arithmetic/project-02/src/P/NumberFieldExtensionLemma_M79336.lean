import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem number_field_extension_lemma : field_degree_condition_of_degree_two := by
  intro sp ch local_congruence_of_intertwining k K _ _ _ _ z g n₀ n₁ hz hg h2 h₀ h₁
  obtain ⟨j, l, l', X, s, b, hx, hb, hex, eva_108⟩ := ch k K z hz
  have key (w : ℕ) : ∃ (e : Fin (dim g w) → K) (J : Fin (dim g w) → ℕ × ℕ × ℕ) (N : ℕ), 2 ≤ w → Dua_100 X w e ∧
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, exists_eq_of_mixed_moments X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : 2 ≤ w
    swap
    · exact ⟨0, 0, 0, fun h => absurd h hw⟩
    obtain ⟨f, hf⟩ := (exists_filtered_section_pair sp X (hg X) h2).2 w hw
    obtain ⟨m1, dot_product_singleton_words⟩ := local_congruence_of_intertwining k K X s b hb z w _ f hf
    obtain ⟨J, h3, h4⟩ := m1 hz
    obtain ⟨⟨e, h5, abv_100⟩, -⟩ := dot_product_singleton_words J h3 h4
    refine ⟨e, J, Finset.univ.sup fun j => (J j).1 + (J j).2.1 + (J j).2.2, fun _ => ⟨h5, fun j => ⟨?_, h3 j⟩, abv_100⟩⟩
    have := Finset.le_sup (f := fun j => (J j).1 + (J j).2.1 + (J j).2.2) (Finset.mem_univ j)
    exact ⟨le_trans (by omega) this, le_trans (by omega) this, le_trans (by omega) this⟩
  choose e J N he using key
  refine ⟨l + l' + (s * (2 * n₀ + n₁ + 1) * finrank_adjoin_le_card_of_galois_labels X + s + finrank_adjoin_le_card_of_galois_labels X) + (homogeneous_elimination_estimate n₀ n₁).sup N, _, X, s, b, e, hex,
    ⟨h2, h₀, h₁⟩, hg X, ⟨j, l, l', by omega, by omega, hx⟩, hb, eva_108, ⟨le_rfl, by omega⟩, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := he w (elimination_weight_bounds h₀ h₁ hw).1
  have := (Finset.le_sup (f := N) hw).trans (Nat.le_add_left _ (l + l' + (s * (2 * n₀ + n₁ + 1) * finrank_adjoin_le_card_of_galois_labels X + s + finrank_adjoin_le_card_of_galois_labels X)))
  exact ⟨a1, J w, fun j => ⟨(a2 j).1.trans ⟨this, this, this⟩, (a2 j).2⟩, a3⟩

end w_arith.ValuedFieldExtensions_5.Data_1
