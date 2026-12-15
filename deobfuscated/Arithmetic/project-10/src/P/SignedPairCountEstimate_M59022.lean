module

public import P.NumberFieldPolynomialBound_M22064

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3

private theorem signed_pair_count_estimate {V Z : ℝ} {m : ℕ} {a b : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, q ∈ S ↔ weierstrass_invariant q.1 q.2 ≠ 0 ∧ ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m])
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((S.filter fun q => 0 < σ * weierstrass_invariant q.1 q.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {q : ℤ × ℤ | q ∈ integer_pair_region σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]} := by
  ext q
  have habs : 0 < σ * weierstrass_invariant q.1 q.2 → |weierstrass_invariant q.1 q.2| = σ * weierstrass_invariant q.1 q.2 := by
    rcases hσ with rfl | rfl <;> intro h
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.mp h)
  simp only [Finset.coe_filter, hS, integer_pair_region, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hV, int_109, ha, hb⟩, hpos⟩
    exact ⟨⟨hpos, habs hpos ▸ hV, int_109⟩, ha, hb⟩
  · rintro ⟨⟨hpos, hV, int_109⟩, ha, hb⟩
    refine ⟨⟨fun h => ?_, habs hpos ▸ hV, int_109, ha, hb⟩, hpos⟩
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos

theorem polynomial_relation_holds_6 : number_field_polynomial_bound_of_lift := by
  intro h_loc_25190 h_loc_876 V Z hV h_le_6061 int_109 m hm a b S hS
  have h1 := h_loc_876 1 (Or.inl rfl)
  have h2 := h_loc_876 (-1) (Or.inr rfl)
  have h_loc_23581 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow int_109 (by norm_num)
  have house_nonneg_1 : 0 ≤ V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by positivity
  rcases lt_or_ge V 1 with hV1 | hV1
  · have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨eva_108, hle, -⟩ := (hS q).mp hq
      have : (1 : ℝ) ≤ ((|weierstrass_invariant q.1 q.2| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs eva_108
      linarith
    have par_101 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have h_loc_13944 : V ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hV.le hV1.le (by norm_num)
    have h_le_3987 : 0 ≤ sum_weights_at_one_and_neg_one * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 := by
      unfold sum_weights_at_one_and_neg_one; have := h1.2.1; have := h2.2.1; positivity
    have h_loc_3471 : sum_weights_at_one_and_neg_one * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold sum_weights_at_one_and_neg_one
      nlinarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, Real.rpow_nonneg hV.le ((5 : ℝ) / 6)]
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h_le_3987]
    linarith
  · have hcard : (S.card : ℝ) =
        ({q : ℤ × ℤ | q ∈ integer_pair_region 1 V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) +
        ({q : ℤ × ℤ | q ∈ integer_pair_region (-1) V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard :
          ℕ) := by
      rw [← signed_pair_count_estimate hS 1 (Or.inl rfl), ← signed_pair_count_estimate hS (-1) (Or.inr rfl),
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← Nat.cast_add]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, one_mul, neg_one_mul, neg_pos]
        constructor
        · intro hq
          rcases lt_trichotomy (weierstrass_invariant q.1 q.2) 0 with h | h | h
          · exact Or.inr ⟨hq, h⟩
          · exact absurd h ((hS q).mp hq).1
          · exact Or.inl ⟨hq, h⟩
        · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
      · rw [Finset.disjoint_filter]
        intro q _ h
        simp only [neg_one_mul, neg_pos, not_lt]
        exact (one_mul (weierstrass_invariant q.1 q.2) ▸ h).le
    have e1 := h_loc_25190 1 (Or.inl rfl) V Z hV1 h_le_6061 m hm a b
    have e2 := h_loc_25190 (-1) (Or.inr rfl) V Z hV1 h_le_6061 m hm a b
    rw [hcard, sum_weights_at_one_and_neg_one, add_mul, add_div]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Corollaries_1.ConductorCount_1
