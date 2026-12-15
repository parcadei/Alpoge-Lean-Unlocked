module
public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private lemma integer_pair_region_subset_box (σ : ℤ) (X Z : ℝ) :
    integer_pair_region σ X Z ⊆
      Set.Icc (-(⌈Z⌉₊ : ℤ)) ⌈Z⌉₊ ×ˢ Set.Icc (-(⌈X + 4 * Z⌉₊ : ℤ)) ⌈X + 4 * Z⌉₊ := by
  rintro ⟨A, B⟩ ⟨hpos, hX, int_109⟩
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hD : |weierstrass_invariant A B| ≤ σ * weierstrass_invariant A B :=
    calc |weierstrass_invariant A B| ≤ |σ| * |weierstrass_invariant A B| :=
          le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hσ)
      _ = σ * weierstrass_invariant A B := by rw [← abs_mul, abs_of_pos hpos]
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
  have hB : |B| ≤ |weierstrass_invariant A B| + 4 * |A| ^ 3 := by
    have h_loc_8971 : 27 * B ^ 2 = weierstrass_invariant A B - 4 * A ^ 3 := by unfold weierstrass_invariant; ring
    have hsq : |B| ≤ B ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have h_loc_14487 : -(4 * A ^ 3) ≤ 4 * |A| ^ 3 := by
      have := neg_abs_le (A ^ 3); rw [abs_pow] at this; linarith
    have := le_abs_self (weierstrass_invariant A B)
    linarith [sq_nonneg B]
  have hA' : ((|A| : ℤ) : ℝ) ≤ ⌈Z⌉₊ :=
    ((Int.cast_le.mpr hA).trans (by exact_mod_cast int_109)).trans (Nat.le_ceil Z)
  have hB' : ((|B| : ℤ) : ℝ) ≤ ⌈X + 4 * Z⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((|weierstrass_invariant A B| : ℤ) : ℝ) ≤ X := (Int.cast_le.mpr hD).trans hX
    have h2 : ((|A| ^ 3 : ℤ) : ℝ) ≤ Z := by exact_mod_cast int_109
    have h3 : ((|B| : ℤ) : ℝ) ≤ ((|weierstrass_invariant A B| + 4 * |A| ^ 3 : ℤ) : ℝ) := Int.cast_le.mpr hB
    push_cast at h1 h2 h3 ⊢
    linarith
  exact ⟨abs_le.mp (by exact_mod_cast hA'), abs_le.mp (by exact_mod_cast hB')⟩

theorem finite_measure_condition_holds_3 : integer_pair_region_finite := fun σ X Z =>
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (integer_pair_region_subset_box σ X Z)

end Corollaries_1.PrimeWeights_3
