module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

private lemma coprime_pair_zero_snd {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (h0 : p.2 = 0) :
    p = (1, 0) ∨ p = (-1, 0) := by
  rw [h0, isCoprime_zero_right, Int.isUnit_iff] at hp
  rcases hp with h | h
  · exact Or.inl (Prod.ext h h0)
  · exact Or.inr (Prod.ext h h0)

private lemma reduced_fraction_unique {p q : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2)
    (hp0 : 0 < p.2) (tan_101 : 0 < q.2) (h : (p.1 : ℚ) / p.2 = q.1 / q.2) : p = q := by
  have hp' : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hq' : (q.2 : ℚ) ≠ 0 := by exact_mod_cast tan_101.ne'
  rw [div_eq_div_iff hp' hq'] at h
  have hz : p.1 * q.2 = q.1 * p.2 := by exact_mod_cast h
  have h1 : p.2 ∣ q.2 := hp.symm.dvd_of_dvd_mul_right ⟨q.1, by linear_combination hz⟩
  have h2 : q.2 ∣ p.2 := hq.symm.dvd_of_dvd_mul_right ⟨p.1, by linear_combination -hz⟩
  have he : p.2 = q.2 := Int.dvd_antisymm hp0.le tan_101.le h1 h2
  rw [he] at hz
  exact Prod.ext (mul_right_cancel₀ tan_101.ne' hz) he

private lemma coprime_pair_eq_of_div_eq {p q : ℤ × ℤ} (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2)
    (hp0 : p.2 < 0) (tan_101 : q.2 < 0) (h : (p.1 : ℚ) / p.2 = q.1 / q.2) : p = q := by
  have key : -p = -q := reduced_fraction_unique (p := -p) (q := -q) hp.neg_neg hq.neg_neg
    (by simpa using hp0) (by simpa using tan_101) (by simpa [neg_div_neg_eq] using h)
  exact neg_inj.mp key

theorem encard_reciprocal_image {T : Set (ℤ × ℤ)} (hT : ∀ p ∈ T, IsCoprime p.1 p.2) {N : ℕ}
    (h : ((2 * N + 2 : ℕ) : ℕ∞) < T.encard) :
    (N : ℕ∞) < (Prod.fst '' ((fun p : ℤ × ℤ => ((p.1 : ℚ) / p.2, (1 : ℚ) / p.2)) '' {p ∈ T | p.2 ≠ 0})).encard := by
  set S := {p ∈ T | p.2 ≠ 0} with hS
  rw [Set.image_image]
  set g : ℤ × ℤ → ℚ := fun p => (p.1 : ℚ) / p.2 with hg
  by_contra hN
  rw [not_lt] at hN
  have hpos : (S ∩ {p | 0 < p.2}).encard ≤ (g '' S).encard := by
    rw [← Set.InjOn.encard_image (f := g)]
    · exact Set.encard_le_encard (Set.image_mono Set.inter_subset_left)
    · intro p hp q hq hpq
      exact reduced_fraction_unique (hT p hp.1.1) (hT q hq.1.1) hp.2 hq.2 hpq
  have hneg : (S ∩ {p | p.2 < 0}).encard ≤ (g '' S).encard := by
    rw [← Set.InjOn.encard_image (f := g)]
    · exact Set.encard_le_encard (Set.image_mono Set.inter_subset_left)
    · intro p hp q hq hpq
      exact coprime_pair_eq_of_div_eq (hT p hp.1.1) (hT q hq.1.1) hp.2 hq.2 hpq
  have h_mem_1940 : S ⊆ (S ∩ {p | 0 < p.2}) ∪ (S ∩ {p | p.2 < 0}) := by
    intro p hp
    rcases lt_or_gt_of_ne hp.2 with h' | h'
    · exact Or.inr ⟨hp, h'⟩
    · exact Or.inl ⟨hp, h'⟩
  have h_le_7875 : S.encard ≤ 2 * N := by
    calc S.encard ≤ (S ∩ {p | 0 < p.2}).encard + (S ∩ {p | p.2 < 0}).encard :=
          (Set.encard_le_encard h_mem_1940).trans (Set.encard_union_le _ _)
      _ ≤ (g '' S).encard + (g '' S).encard := add_le_add hpos hneg
      _ ≤ (N : ℕ∞) + N := add_le_add hN hN
      _ = 2 * N := (two_mul _).symm
  have h_mem_2282 : T ⊆ S ∪ {((1 : ℤ), (0 : ℤ)), (-1, 0)} := by
    intro p hp
    by_cases h0 : p.2 = 0
    · right
      rcases coprime_pair_zero_snd (hT p hp) h0 with e | e
      · exact Or.inl e
      · exact Or.inr e
    · exact Or.inl ⟨hp, h0⟩
  have h_le_3913 : T.encard ≤ 2 * N + 2 := by
    calc T.encard ≤ S.encard + ({((1 : ℤ), (0 : ℤ)), (-1, 0)} : Set (ℤ × ℤ)).encard :=
          (Set.encard_le_encard h_mem_2282).trans (Set.encard_union_le _ _)
      _ = S.encard + 2 := by rw [Set.encard_pair (by decide)]
      _ ≤ 2 * N + 2 := add_le_add h_le_7875 le_rfl
  push_cast at h
  exact absurd (h.trans_le h_le_3913) (lt_irrefl _)

end Corollaries_1.Integral
