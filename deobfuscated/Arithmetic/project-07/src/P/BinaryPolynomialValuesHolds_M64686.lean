module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

namespace MvPolynomialRoots

lemma card_symmetric_integer_interval_le {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ)).card : ℝ) ≤ X := by
  rw [Int.card_Icc]
  simpa using Nat.floor_le hX

lemma mem_interval_nat_floor {n : ℤ} {X : ℝ} (h1 : 1 ≤ n) (hX : (n : ℝ) ≤ X) :
    n ∈ Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  refine Finset.mem_Icc.2 ⟨h1, ?_⟩
  exact Nat.cast_le.2 (Nat.le_floor (by exact_mod_cast hX))

lemma card_thin_box_le {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2)) :
    (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := by
  have hsub : T ⊆ (Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 3⌋₊ : ℤ)) ∪
      (Finset.Icc (1 : ℤ) (⌊B * Y ^ 3⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5 | h5⟩ := hT z hz
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨mem_interval_nat_floor h1 h5, mem_interval_nat_floor h2 h4⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.2 ⟨mem_interval_nat_floor h1 h3, mem_interval_nat_floor h2 h5⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have h_le_5311 : 0 ≤ Y ^ 2 := by positivity
  have h_le_5584 : 0 ≤ Y ^ 3 := by positivity
  calc (T.card : ℝ) ≤ _ := hc'
    _ ≤ Y ^ 2 * Y ^ 3 + B * Y ^ 3 * Y ^ 2 :=
        add_le_add
          (mul_le_mul (card_symmetric_integer_interval_le h_le_5311) (card_symmetric_integer_interval_le h_le_5584) (Nat.cast_nonneg _) h_le_5311)
          (mul_le_mul (card_symmetric_integer_interval_le (by positivity)) (card_symmetric_integer_interval_le h_le_5311)
            (Nat.cast_nonneg _) (by positivity))
    _ = (1 + B) * Y ^ 5 := by ring

lemma exists_support_of_degree_ge_two {f : BinaryPolynomial_1} {i : Fin 2} (h : 2 ≤ f.degreeOf i) :
    ∃ m ∈ f.support, 2 ≤ m i := by
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact (Finset.le_sup_iff (by decide)).1 h

lemma exists_support_sum_ge_three {f : BinaryPolynomial_1} (h : 3 ≤ f.totalDegree) :
    ∃ m ∈ f.support, 3 ≤ m 0 + m 1 := by
  rw [MvPolynomial.totalDegree] at h
  obtain ⟨m, hm, h3⟩ := (Finset.le_sup_iff (by decide)).1 h
  refine ⟨m, hm, ?_⟩
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h3

lemma sq_le_of_pow_product_le {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 2 ≤ j)
    (h : a ^ i * b ^ j ≤ W) : b ^ 2 ≤ W :=
  calc b ^ 2 ≤ b ^ j := pow_le_pow_right₀ hb hj
    _ ≤ a ^ i * b ^ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    _ ≤ W := h

lemma min_cube_le_of_monomial_le {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hij : 3 ≤ i + j)
    (h : a ^ i * b ^ j ≤ W) : min a b ^ 3 ≤ W := by
  have ht : 1 ≤ min a b := le_min ha hb
  have exc_101 : 0 ≤ min a b := zero_le_one.trans ht
  calc min a b ^ 3 ≤ min a b ^ (i + j) := pow_le_pow_right₀ ht hij
    _ = min a b ^ i * min a b ^ j := pow_add _ _ _
    _ ≤ a ^ i * b ^ j := mul_le_mul (pow_le_pow_left₀ exc_101 (min_le_left _ _) _)
        (pow_le_pow_left₀ exc_101 (min_le_right _ _) _) (by positivity) (by positivity)
    _ ≤ W := h

lemma le_pow_of_pow_le {a Y : ℝ} {n k : ℕ} (ha : 0 ≤ a) (hY : 0 ≤ Y) (hn : n ≠ 0)
    (h : a ^ n ≤ Y ^ (k * n)) : a ≤ Y ^ k := by
  rw [pow_mul] at h
  exact (pow_le_pow_iff_left₀ ha (by positivity) hn).1 h

end MvPolynomialRoots

open MvPolynomialRoots in
theorem binary_polynomial_values_holds : binary_polynomial_values := by
  intro f S hdom hpos h_le_3987 h_loc_18111 h_mem_2233
  obtain ⟨c, hc, hdom⟩ := hdom
  obtain ⟨m₁, hm₁, h_arg_1668⟩ := exists_support_of_degree_ge_two h_loc_18111
  obtain ⟨m₃, h_loc_22255, h_arg_12460⟩ := exists_support_sum_ge_three h_le_3987
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℤ × ℤ) (Y : ℝ), 0 ≤ Y → ((z.1 : ℚ), (z.2 : ℚ)) ∈ S →
      (z.2 : ℝ) ≤ Y ^ 3 → (∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6) →
      (z.1 : ℝ) ≤ B * Y ^ 3 := by
    rcases h_mem_2233 with h0 | ⟨A, hA⟩
    · obtain ⟨m₀, hm₀, h_loc_7560⟩ := exists_support_of_degree_ge_two h0
      refine ⟨1, zero_le_one, fun z Y hY hz _ h_monic_17 => ?_⟩
      obtain ⟨h1, h2⟩ := hpos _ hz
      dsimp only at h1 h2
      have h_loc_21736 : (1 : ℝ) ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
      have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
      have hsq := sq_le_of_pow_product_le h2' h_loc_21736 h_loc_7560 ((mul_comm _ _).le.trans (h_monic_17 m₀ hm₀))
      rw [one_mul]
      exact le_pow_of_pow_le (by linarith) hY two_ne_zero hsq
    · refine ⟨|(A : ℝ)|, abs_nonneg _, fun z Y hY hz hz2 _ => ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 (hA _ hz)
      push_cast at h
      have h2 : (0 : ℝ) < z.2 := by
        have := (hpos _ hz).2
        dsimp only at this
        exact_mod_cast this
      calc (z.1 : ℝ) ≤ A * z.2 := h
        _ ≤ |(A : ℝ)| * z.2 := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
        _ ≤ |(A : ℝ)| * Y ^ 3 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
  set K : ℝ := max 1 (1 / (c : ℝ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨1, 1 / 6, (1 + B) * K ^ (5 / 6 : ℝ), one_ne_zero, by norm_num, fun N hN T hT => ?_⟩
  have lie_103 : 0 ≤ N := zero_le_one.trans hN
  have hKN : 0 ≤ K * N := by positivity
  set Y : ℝ := (K * N) ^ (1 / 6 : ℝ) with h_loc_21456
  have hY : 0 ≤ Y := Real.rpow_nonneg hKN _
  have h_le_4769 : Y ^ 6 = K * N := by
    rw [h_loc_21456, ← Real.rpow_natCast, ← Real.rpow_mul hKN]
    norm_num
  have h_loc_9766 : Y ^ 5 = K ^ (5 / 6 : ℝ) * N ^ (5 / 6 : ℝ) := by
    rw [h_loc_21456, ← Real.rpow_natCast, ← Real.rpow_mul hKN, ← Real.mul_rpow (by positivity) lie_103]
    norm_num
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2) := by
    intro z hz
    obtain ⟨h_mem_158, -, h_le_7404⟩ := hT z hz
    obtain ⟨h1, h2⟩ := hpos _ h_mem_158
    dsimp only at h1 h2
    have h_integrable_63 : 1 ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
    have h2i : 1 ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
    have h_loc_21736 : (1 : ℝ) ≤ z.1 := by exact_mod_cast h_integrable_63
    have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast h2i
    have h_monic_17 : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6 := by
      intro m hm
      have h := (Rat.cast_le (K := ℝ)).2 (hdom _ h_mem_158 m hm)
      change _ ≤ ((|val f z| : ℚ) : ℝ) at h
      push_cast at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.1), abs_of_pos (by linarith : (0 : ℝ) < z.2)] at h
      rw [h_le_4769]
      have hle : (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := by
        rw [le_div_iff₀ hc']
        linarith
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := hle
        _ = (1 / c) * N := by ring
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) lie_103
    have hz2 : (z.2 : ℝ) ≤ Y ^ 3 :=
      le_pow_of_pow_le (by linarith) hY two_ne_zero
        (by simpa using sq_le_of_pow_product_le h_loc_21736 h2' h_arg_1668 (h_monic_17 m₁ hm₁))
    have stable_subspace_of_commuting_span : min (z.1 : ℝ) z.2 ≤ Y ^ 2 :=
      le_pow_of_pow_le (by positivity) hY three_ne_zero
        (by simpa using min_cube_le_of_monomial_le h_loc_21736 h2' h_arg_12460 (h_monic_17 m₃ h_loc_22255))
    exact ⟨h_integrable_63, h2i, hB z Y hY h_mem_158 hz2 h_monic_17, hz2, min_le_iff.1 stable_subspace_of_commuting_span⟩
  calc (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := card_thin_box_le hB0 hY T exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = (1 + B) * K ^ (5 / 6 : ℝ) * N ^ (1 - 1 / 6 : ℝ) := by
      rw [h_loc_9766]
      norm_num
      ring

end w_arith.Deduction_1.BinaryValues_1
