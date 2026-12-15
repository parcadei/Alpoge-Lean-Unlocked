import P.ModelLiftingPrinciples_M96740

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open w_arith.PolynomialLinearAlgebra_1.Order

private lemma filter_lt_append_filter_eq {d : ℕ} (col : Fin d → ℕ) (t : ℕ) :
    ∀ l : List (Fin d), l.Pairwise (fun i j => col i ≤ col j) →
      l.filter (fun i => decide (col i ≤ t)) =
        l.filter (fun i => decide (col i < t)) ++ l.filter (fun i => decide (col i = t))
  | [], _ => rfl
  | i :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := filter_lt_append_filter_eq col t l hl.2
    rcases lt_trichotomy (col i) t with h | h | h
    · have h1 : col i ≤ t := h.le
      have h2 : col i ≠ t := h.ne
      simp [h, h1, h2, ih]
    · have hnil : l.filter (fun i => decide (col i < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := hl.1 j hj
        simp only [decide_eq_true_eq, not_lt]
        omega
      rw [hnil] at ih
      simp [h, hnil, ih]
    · have h1 : ¬col i ≤ t := by omega
      have h2 : col i ≠ t := by omega
      have h3 : ¬col i < t := by omega
      simp [h1, h2, h3, ih]

private lemma color_fiber_card_product {d : ℕ} (col : Fin d → ℕ) (hcol : Monotone col) (t : ℕ) :
    card_le_of_derivative_lower_bound ({i | col i ≤ t} : Finset (Fin d)) =
      card_le_of_derivative_lower_bound ({i | col i < t} : Finset (Fin d)) * card_le_of_derivative_lower_bound ({i | col i = t} : Finset (Fin d)) := by
  unfold card_le_of_derivative_lower_bound
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [filter_lt_append_filter_eq col t _ ((List.pairwise_lt_finRange d).imp fun h => hcol h.le)]
  simp [exists_eventual_affine_exponent, List.map_append, List.prod_append]

theorem continuity_on_finite_configuration : height_bound_hypothesis_1 := by
  intro indexed_block_matrix k d R x L a col φ ha hx hcols h_le_99 hφ t
  have hx' : Continuous fun θ => (x θ).exists_integral_polynomial_simple_root :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp hx)) _
  have key : ∀ s : ℕ, φ (card_le_of_derivative_lower_bound ({i | col i ≤ s} : Finset (Fin d))) = card_le_of_derivative_lower_bound {i | col i ≤ s} := by
    intro s
    have avoid : ∀ θ i, (R.y (x θ).exists_integral_polynomial_simple_root i).re ≠ a (s + 1) := by
      intro θ i heq
      obtain ⟨col', hc'⟩ := hcols θ
      have hb := (hc'.2 i).2
      rw [heq] at hb
      have h1 := ha.lt_iff_lt.mp hb.1
      have h2 := ha.lt_iff_lt.mp hb.2
      omega
    have h := (indexed_block_matrix d R (fun θ => (x θ).exists_integral_polynomial_simple_root) (a (s + 1)) φ hx' avoid hφ).2
    have h_loc_4613 : (Finset.univ.filter fun i => (R.y (x 0).exists_integral_polynomial_simple_root i).re < a (s + 1)) =
        Finset.univ.filter fun i => col i ≤ s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := (h_le_99.2 i).2
      constructor
      · intro hi
        by_contra hc
        have : a (s + 1) ≤ a (col i) := ha.monotone (by omega)
        linarith [hb.1]
      · intro hi
        have : a (col i + 1) ≤ a (s + 1) := ha.monotone (by omega)
        linarith [hb.2]
    rwa [h_loc_4613] at h
  have hlt : φ (card_le_of_derivative_lower_bound ({i | col i < t} : Finset (Fin d))) = card_le_of_derivative_lower_bound {i | col i < t} := by
    cases t with
    | zero =>
      have : (Finset.univ.filter fun i : Fin d => col i < 0) = ∅ := by ext i; simp
      rw [this]
      have h1 : card_le_of_derivative_lower_bound (∅ : Finset (Fin d)) = 1 := by simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]
      rw [h1, map_one]
    | succ s =>
      have : (Finset.univ.filter fun i => col i < s + 1) = Finset.univ.filter fun i => col i ≤ s := by
        ext i; simp
      rw [this]
      exact key s
  refine ⟨key t, ?_⟩
  have h := key t
  rw [color_fiber_card_product col h_le_99.1 t, map_mul, hlt] at h
  exact mul_left_cancel h

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
