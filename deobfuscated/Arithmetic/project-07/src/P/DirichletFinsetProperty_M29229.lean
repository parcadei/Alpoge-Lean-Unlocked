module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

namespace PolynomialFiniteProduct

theorem val_flip_signs (f : BinaryPolynomial_1) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem binary_value_condition_neg {f : BinaryPolynomial_1} {S : Set (ℚ × ℚ)} (h : binary_value_condition_1 f S) : binary_value_condition_1 (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [val_flip_signs] using h3⟩

end PolynomialFiniteProduct

open PolynomialFiniteProduct in
theorem dirichlet_finset_property : binary_value_approximation_condition := by
  intro hW h_loc_21030 h_loc_10562 h_arg_1425 h_loc_15488 h_mem_1944 h_le_5627 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := h_loc_21030 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := h_loc_21030 (-f) Set.univ (Or.inr rfl) (binary_value_condition_neg hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [val_flip_signs, hz]⟩
    choose pt exists_ad_nilpotent_eigenvector_of_row_pairings using hpre
    obtain ⟨x, y, hxy⟩ := h_loc_10562 (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, h_loc_12021⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have h_le_1494 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_le_1494
      exact hxy l (by simp [hl]) _ (by simpa using h_loc_12021)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, h_loc_12021⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [val_flip_signs] at hz
      have h_le_1494 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_le_1494
      exact hxy l (by simp [hl]) _ (by simpa using h_loc_12021)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [exists_ad_nilpotent_eigenvector_of_row_pairings, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact h_arg_1425 f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := h_le_5627 f (h_mem_1944 f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact h_loc_15488 f hQ hInj

end w_arith.Deduction_1.BinaryValues_1
