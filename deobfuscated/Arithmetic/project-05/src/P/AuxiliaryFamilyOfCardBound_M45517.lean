module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open w_arith.V.EffectiveForm_1

theorem auxiliary_family_of_card_bound {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) {C : Type} [Field C] [CharZero C] {a : ℕ}
    (u : Fin a → C) (hu : AlgebraicIndependent ℚ u) {ι : Type} [Fintype ι] (W : ι → C) (m : ℕ)
    (hm : a + Fintype.card ι + 1 ≤ m) (hW : ∀ i, Alg_102 m u (W i)) :
    ∃ T₀ : Finset ι, AlgebraicIndependent ℚ (fun t : T₀ => W t) ∧
      ∀ i, Alg_102 (G m) (fun t : T₀ => W t) (W i) := by
  classical
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset ι => AlgebraicIndependent ℚ (fun t : s => W t)) Finset.card
    ⟨∅, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      haveI : IsEmpty (∅ : Finset ι) := ⟨fun ⟨_, hx⟩ => by simp at hx⟩
      exact algebraicIndependent_empty_type⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₀ hmax
  refine ⟨T₀, hT₀, fun i => ?_⟩
  have extended_function_family : FinitelyIndexedField.Inv_100 (⟨C, Fin a, u, hu⟩ : FinitelyIndexedField) m
      (fun o : Option T₀ => o.elim (W i) fun t => W t) := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin a) ≤ m
      rw [Fintype.card_fin]; omega
    · rw [Fintype.card_option, Fintype.card_coe]
      have := Finset.card_le_univ T₀; omega
    · rintro (_ | t) <;> exact hW _
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option T₀ => o.elim (W i) fun t => W t) := by
    intro h
    by_cases hi : i ∈ T₀
    · have : (none : Option T₀) = some ⟨i, hi⟩ := h.injective (by rfl)
      cases this
    · set S : Finset ι := insert i T₀
      have key : ∀ z : S, (z : ι) ∉ T₀ → (z : ι) = i :=
        fun z hz => (Finset.mem_insert.1 z.2).resolve_right hz
      let f : S → Option T₀ :=
        fun t => if h : (t : ι) ∈ T₀ then some ⟨t, h⟩ else none
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        by_cases hx : (x : ι) ∈ T₀ <;> by_cases hy : (y : ι) ∈ T₀
        · simp only [f, dif_pos hx, dif_pos hy, Option.some.injEq] at hxy
          exact Subtype.mk.inj hxy
        · simp only [f, dif_pos hx, dif_neg hy] at hxy
          cases hxy
        · simp only [f, dif_neg hx, dif_pos hy] at hxy
          cases hxy
        · rw [key x hx, key y hy]
      have h' : AlgebraicIndependent ℚ (fun t : S => W t) := by
        convert h.comp f hf using 1
        funext t
        by_cases ht : (t : ι) ∈ T₀
        · simp only [Function.comp_apply, f, dif_pos ht, Option.elim_some]
        · simp only [Function.comp_apply, f, dif_neg ht, Option.elim_none]
          rw [key t ht]
      have h1 := hmax _ h'
      have h2 : T₀.card < S.card := Finset.card_lt_card (Finset.ssubset_insert hi)
      omega
  exact hL.2.2.1 (⟨C, Fin a, u, hu⟩ : FinitelyIndexedField) m (Option T₀) _ extended_function_family h_linIndep_45

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
