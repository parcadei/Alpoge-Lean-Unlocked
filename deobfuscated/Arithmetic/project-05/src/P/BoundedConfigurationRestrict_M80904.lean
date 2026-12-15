module
public import P.FractionalLinearDifference_M62941

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open w_arith.V.EffectiveForm_1

private theorem exists_five_distinct_of_encard_gt_four {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem bounded_polynomial_configuration.bounded_configuration_restrict {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : bounded_polynomial_configuration g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : bounded_polynomial_configuration b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem bounded_tuple_condition.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : bounded_tuple_condition b T p) (f : Fin n → Fin m) : bounded_tuple_condition b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem dedekind_field_criterion_3 : dedekind_valuation_condition := by
  intro G G' hGG' h_loc_5995 h_loc_17868 h_arg_11731 h_loc_11649 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have h_le_5897 : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have h_le_4842 : g ≤ G (G g) := (hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound _).le
  rcases h_loc_11649 g S p hS hp hp3 with h_loc_19040 | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (h_loc_19040 z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, h_loc_23872⟩ := exists_five_distinct_of_encard_gt_four (not_le.1 h4)
  have h_loc_21903 : bounded_tuple_condition (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (h_loc_23872 j) i
  refine Or.inr fun z hz i => ?_
  by_cases h_arg_3578 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, h_arg_3578⟩ i).mono hb
  have hon : distance_condition (G (G g)) z (p (e 0)) ∧ distance_condition (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := h_loc_17868 (G g) S hS a b c hab (p ∘ f) w
        (hp.bounded_configuration_restrict f (fun k => he _) (hG.weight_lt_of_boundary_bound g).le) hw h_loc_23872 (h_loc_21903.comp f) z ⟨hz, h_arg_3578⟩
      exact ⟨h 0, h 1⟩
    · have h := h_arg_11731 (G g) S hS c r hr (p ∘ e) w (hp.bounded_configuration_restrict e he (hG.weight_lt_of_boundary_bound g).le) hw h_loc_23872
        (h_loc_21903.comp e) z ⟨hz, h_arg_3578⟩
      exact ⟨h 0, h 1⟩
  have eva_108 : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (h_loc_5995 (G (G g)) _ _ z (p i) eva_108 ((hp.2.2 _ _).mono h_le_4842) hon.1 hon.2
    ((hp.2.2 _ _).mono h_le_4842) ((hp.2.2 _ _).mono h_le_4842) ⟨t, by rw [dist_eq_norm, ht]⟩).mono h_le_5897

theorem finite_set_number_field_condition : field_local_condition :=
  fun G G' hL h_loc_5995 h_loc_17868 h_arg_11731 h_loc_11649 g S p hS hp hp3 =>
    (dedekind_field_criterion_3 G G' hL h_loc_5995 h_loc_17868 h_arg_11731 h_loc_11649 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end Corollaries_1.NumberFieldPolynomials_4
