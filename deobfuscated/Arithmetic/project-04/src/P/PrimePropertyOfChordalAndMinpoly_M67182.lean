import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module
open scoped Classical

private theorem valuation_div_sub_div_lt {L : Type} [Field L] [NumberField L] (w : FinitePlace L) {a b a' b' : L} (ha : a ≠ 0)
    (hb : b ≠ 0) (h₁ : w (a' - a) < w a) (h₂ : w (b' - b) < w b) : w (a' / b' - a / b) < w (a / b) := by
  have weight_add : 0 < w a := FinitePlace.pos_iff.2 ha
  have exists_diagonalizing_matrix : 0 < w b := FinitePlace.pos_iff.2 hb
  have hle : w b ≤ w b' := by
    have h := w.add_le b' (-(b' - b))
    rw [map_neg_eq_map, show b' + -(b' - b) = b by ring] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · exact absurd h₂ (not_lt.2 h)
  have h_lt_966 : 0 < w b' := exists_diagonalizing_matrix.trans_le hle
  have hb' : b' ≠ 0 := FinitePlace.pos_iff.1 h_lt_966
  have e : a' / b' - a / b = ((a' - a) * b + -(a * (b' - b))) / (b' * b) := by field_simp; ring
  have h := w.add_le ((a' - a) * b) (-(a * (b' - b)))
  rw [map_neg_eq_map, map_mul, map_mul] at h
  have h' : w ((a' - a) * b + -(a * (b' - b))) < w a * w b :=
    h.trans_lt (max_lt (mul_lt_mul_of_pos_right h₁ exists_diagonalizing_matrix) (mul_lt_mul_of_pos_left h₂ weight_add))
  rw [e, map_div₀, map_div₀, map_mul, div_lt_div_iff₀ (by positivity) exists_diagonalizing_matrix]
  calc _ < w a * w b * w b := mul_lt_mul_of_pos_right h' exists_diagonalizing_matrix
    _ ≤ w a * (w b' * w b) := by rw [mul_assoc]; gcongr

theorem prime_property_of_chordal_and_minpoly : finite_place_chordal_distance_properties → number_field_root_condition_3 → polynomial_height_condition_7 → number_field_specialization_condition_1 → arithmetic_factorization_condition := by
  intro projection_eq_of_bracket_eq_zero number_field_root_condition_holds_1 polynomial_height_condition_holds_10 minpoly_of_scaled_corrections K L _ _ _ _ s w p D M c Y P Q f hp hw hM hD hc hY hP hQ h
  have wp : 0 < w (p : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hl : 0 ≤ -Real.log (w (p : L)) := neg_nonneg.2 (Real.log_nonpos wp.le hw.le)
  set l := -Real.log (w (p : L)) with hl'
  let H : L[X] → K → Prop := fun G x => w (G.eval (s x)) ≤ w (G.eval (f x) - G.eval (s x))
  obtain ⟨G, hG, hne_106, differential_eq⟩ : ∃ G : L[X], G.natDegree ≤ c ∧ (∀ x ∈ Y, G.eval (s x) ≠ 0) ∧
      Y.card ≤ 2 * (Y.filter (H G)).card := by
    have hsub : Y ⊆ Y.filter (H P) ∪ Y.filter (H Q) := by
      intro x hx
      by_contra hn
      simp only [mem_union, mem_filter, hx, true_and, not_or, H, not_le] at hn
      exact absurd (valuation_div_sub_div_lt w (h x hx).1 (h x hx).2.1 hn.1 hn.2) (not_lt.2 (h x hx).2.2)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rcases le_total (Y.filter (H P)).card (Y.filter (H Q)).card with hh | hh
    · exact ⟨Q, hQ, fun x hx => (h x hx).2.1, by omega⟩
    · exact ⟨P, hP, fun x hx => (h x hx).1, by omega⟩
  set Y₁ := Y.filter (H G) with h_loc_480
  have h_subset_114 : Y₁ ⊆ Y := filter_subset _ _
  let rel : K → K → Prop := fun x a => w (s x - s a) ≤ w (f x - s x)
  have encard_bounded_polynomial_pairs_le := polynomial_height_condition_holds_10 K Y₁ rel Y.card c hc hY differential_eq (by
    intro T hT hme_102
    by_contra hn
    push Not at hn
    have inv := Function.leftInverse_invFun s.injective
    obtain ⟨z, hz, hlt⟩ := number_field_root_condition_holds_1 L w G (T.image s) (fun z => f (Function.invFun s z))
      (by rw [card_image_of_injective _ s.injective]; omega)
      (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact hne_106 x (h_subset_114 (hT hx)))
      (by
        intro z hz z' hz' eva_108
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hz'
        simp only [inv x]
        exact not_le.1 (hn x hx a ha fun e => eva_108 (by rw [e])))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    simp only [inv x] at hlt
    exact absurd hlt (not_lt.2 (mem_filter.1 (hT hx)).2))
  let nu : K × K → ℕ := fun q => (Y.filter fun x =>
    ¬ exi_103 w ![(s x - s q.1) / s (q.2 - q.1), 1] ![(f x - s q.1) / s (q.2 - q.1), 1] < 1).card
  obtain ⟨q, hq, hmax⟩ := exists_max_image Y.offDiag nu (by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < Y.card by omega)
    exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩⟩)
  refine ⟨q.1, q.2 - q.1, sub_ne_zero.2 (mem_offDiag.1 hq).2.2.symm, ?_⟩
  let I : K → Finset K := fun a => Y₁.filter fun x => x ≠ a ∧ rel x a
  have h_loc_17611 : (0 : ℝ) ≤ (D : ℝ) / M := by positivity
  have loc : ∀ a ∈ Y₁, ((I a).card : ℝ) * l ≤ (2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))| := by
    intro a ha
    have eva_108 : ∀ i ∈ I a, s i - s a ≠ 0 := fun i hi =>
      sub_ne_zero.2 fun e => (mem_filter.1 hi).2.1 (s.injective e)
    have := minpoly_of_scaled_corrections L K w p D M (nu q) (I a) (fun x => s x - s a) hp hw hM eva_108
      (by
        intro i _ j _
        have e : (s i - s a) / (s j - s a) = s.toRatAlgHom ((i - a) / (j - a)) := by simp
        simp only [e]
        rw [minpoly.algHom_eq _ s.injective]
        exact (minpoly.natDegree_le _).trans hD)
      (by
        intro i hi
        have hi' := mem_filter.1 hi
        refine le_trans (card_le_card ?_) (hmax (a, i) (mem_offDiag.2 ⟨h_subset_114 ha, h_subset_114 hi'.1, hi'.2.1.symm⟩))
        intro j hj
        obtain ⟨hj, he⟩ := mem_filter.1 hj
        have hj' := mem_filter.1 hj
        have wi : 0 < w (s i - s a) := FinitePlace.pos_iff.2 (eva_108 i hi)
        refine mem_filter.2 ⟨h_subset_114 hj'.1, ?_⟩
        simp only [map_sub]
        rw [(projection_eq_of_bracket_eq_zero L w _ _ 0).2.2.2.2 (by rw [map_div₀, he, div_self wi.ne']), ← sub_div, map_div₀, div_lt_one wi,
          not_lt, ← he, show s j - s a - (f j - s a) = -(f j - s j) by ring, map_neg_eq_map]
        exact hj'.2.2)
    refine this.trans ?_
    gcongr
    exact (filter_subset _ _).trans h_subset_114
  have lie_102 : ((Y₁ ×ˢ Y₁).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card = ∑ a ∈ Y₁, (I a).card := by
    simp only [card_filter, I]
    rw [sum_product_right]
  have h_loc_10257 : (Y.card : ℝ) ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) := by
    have : Y.card ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, (I a).card := by rw [← lie_102]; convert encard_bounded_polynomial_pairs_le
    exact_mod_cast this
  calc (Y.card : ℝ) ^ 2 * l ≤ (64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ)) * l := by gcongr
    _ = 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) * l := by rw [mul_assoc, sum_mul]
    _ ≤ 64 * c * ∑ a ∈ Y, ((2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))|) := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum loc).trans ?_) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg h_subset_114 fun _ _ _ => by positivity
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm, nsmul_eq_mul]
      simp only [nu]
      ring

end NumberFieldPolynomials_1.RationalBoxApproximation
