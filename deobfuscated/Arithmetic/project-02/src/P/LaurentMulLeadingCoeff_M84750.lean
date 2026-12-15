import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.IntegerFinset_1

variable {R : Type} [CommRing R]

private theorem laurent_mul_leading_coeff {y z : R⸨X⸩} {a b : ℤ} (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have key : ∀ m, ∀ weighted_polynomial_degree ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support m,
      a ≤ weighted_polynomial_degree.1 ∧ b ≤ weighted_polynomial_degree.2 ∧ weighted_polynomial_degree.1 + weighted_polynomial_degree.2 = m := by
    intro m weighted_polynomial_degree hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    exact ⟨not_lt.1 fun h => h1 (hy _ h), not_lt.1 fun h => h2 (hz _ h), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    have := key m weighted_polynomial_degree hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (a, b) (fun weighted_polynomial_degree hij eva_108 => ?_) (fun hab => ?_)
    · have := key _ weighted_polynomial_degree hij
      exact absurd (Prod.ext (by omega) (by omega)) eva_108
    · by_contra eva_108
      apply hab
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul eva_108, right_ne_zero_of_mul eva_108, rfl⟩

private theorem period_frame_polynomial_relation {W T : R⸨X⸩} {q : ℤ} (hT : ∀ m < 1, T.coeff m = 0) (pol_110 : T.coeff 1 = 1)
    (h_le_8599 : ∀ m < q, (W * T).coeff m = 0) :
    (∀ m < q - 1, W.coeff m = 0) ∧ W.coeff (q - 1) = (W * T).coeff q := by
  have hW : ∀ m < q - 1, W.coeff m = 0 := by
    intro m hm
    by_contra eva_108
    have h_loc_8593 : W ≠ 0 := fun h => eva_108 (by simp [h])
    have h_loc_11950 : W.order ≤ m := HahnSeries.order_le_of_coeff_ne_zero eva_108
    have h := (laurent_mul_leading_coeff (a := W.order) (b := 1)
      (fun p hp => HahnSeries.coeff_eq_zero_of_lt_order hp) hT).2
    rw [pol_110, mul_one, ← HahnSeries.leadingCoeff_eq, h_le_8599 _ (by omega)] at h
    exact HahnSeries.leadingCoeff_ne_zero.2 h_loc_8593 h.symm
  refine ⟨hW, ?_⟩
  have h := (laurent_mul_leading_coeff hW hT).2
  rw [sub_add_cancel, pol_110, mul_one] at h
  exact h.symm

private theorem single_coeff_eq_zero_of_lt (m : ℤ) (c : R) : ∀ p < m, (single m c : R⸨X⸩).coeff p = 0 :=
  fun _ hp => HahnSeries.coeff_single_of_ne hp.ne

private theorem leading_coeff_preserved_by_unit_multiplier {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) {k : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem map_constant_mul_laurent_series (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (c : R) (y : R⸨X⸩) :
    Φ (single 0 c * y) = single 0 c * Φ y := by
  rw [← algebra_map_eq_single_zero_3, map_mul, AlgEquiv.commutes]

theorem coeff_sub_of_multiplier (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : has_unit_multiplier 1 Φ) (n : ℤ) (hn : 1 ≤ n)
    (hs : ∀ m < n + 1, (Φ (single 1 1) - single 1 1).coeff m = 0) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) :
    (∀ m < k + n, (Φ y - y).coeff m = 0) ∧
      (Φ y - y).coeff (k + n) = k * (Φ (single 1 1)).coeff (n + 1) * y.coeff k := by
  set T := Φ (single 1 1) with h_arg_14208
  set a := T.coeff (n + 1) with h_loc_17518
  obtain ⟨adj_101, h_le_8034⟩ := leading_coeff_preserved_by_unit_multiplier hΦ (single_coeff_eq_zero_of_lt 1 (1 : R))
  have pol_110 : T.coeff 1 = 1 := by rw [h_le_8034, HahnSeries.coeff_single_same]
  have hTs : (T - single 1 1).coeff (n + 1) = a := by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  have hmul : ∀ m : ℤ, Φ (single (m + 1) 1) - single (m + 1) 1 =
      (Φ (single m 1) - single m 1) * T + single m 1 * (T - single 1 1) := by
    intro m
    have : (single (m + 1) 1 : R⸨X⸩) = single m 1 * single 1 1 := by
      rw [HahnSeries.single_mul_single, mul_one]
    rw [this, map_mul]
    ring
  have height_linear_forms_le : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) →
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a →
      (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) ∧
        (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a := by
    intro m h1 h2
    obtain ⟨A1, A2⟩ := laurent_mul_leading_coeff h1 adj_101
    obtain ⟨vector_submodule_of_matrix, differential_field_condition_11⟩ := laurent_mul_leading_coeff (single_coeff_eq_zero_of_lt m (1 : R)) hs
    rw [hmul]
    have e1 : m + 1 + n = m + n + 1 := by ring
    have e2 : m + 1 + n = m + (n + 1) := by ring
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [HahnSeries.coeff_add, A1 p (by omega), vector_submodule_of_matrix p (by omega), add_zero]
    · rw [HahnSeries.coeff_add, e1, A2, h2, pol_110, ← e1, e2, differential_field_condition_11, hTs, HahnSeries.coeff_single_same]
      push_cast
      ring
  have h_loc_3218 : ∀ m : ℤ, (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) →
      (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a →
      (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
        (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m h1 h2
    have hW : (Φ (single m 1) - single m 1) * T =
        (Φ (single (m + 1) 1) - single (m + 1) 1) - single m 1 * (T - single 1 1) := by
      rw [hmul]; ring
    obtain ⟨vector_submodule_of_matrix, differential_field_condition_11⟩ := laurent_mul_leading_coeff (single_coeff_eq_zero_of_lt m (1 : R)) hs
    have e2 : m + 1 + n = m + (n + 1) := by ring
    have hq : ∀ p < m + 1 + n, ((Φ (single m 1) - single m 1) * T).coeff p = 0 := by
      intro p hp
      rw [hW, HahnSeries.coeff_sub, h1 p hp, vector_submodule_of_matrix p (by omega), sub_zero]
    obtain ⟨C1, card_common_zeros_le_of_not_dvd⟩ := period_frame_polynomial_relation adj_101 pol_110 hq
    have spe_100 : m + 1 + n - 1 = m + n := by ring
    rw [spe_100] at C1 card_common_zeros_le_of_not_dvd
    refine ⟨C1, ?_⟩
    rw [card_common_zeros_le_of_not_dvd, hW, HahnSeries.coeff_sub, h2, e2, differential_field_condition_11, hTs, HahnSeries.coeff_single_same]
    push_cast
    ring
  have hmono : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      have : (single (0 : ℤ) (1 : R) : R⸨X⸩) = 1 := rfl
      refine ⟨fun _ _ => ?_, ?_⟩ <;> simp [this]
    | succ i ih => exact_mod_cast height_linear_forms_le i ih.1 ih.2
    | pred i ih =>
      have e : -(i : ℤ) - 1 + 1 = -i := by ring
      exact h_loc_3218 (-(i : ℤ) - 1) (by rw [e]; exact ih.1) (by rw [e]; exact_mod_cast ih.2)
  have h_loc_6107 : ∀ (m : ℤ) (c : R), Φ (single m c) - single m c = single 0 c * (Φ (single m 1) - single m 1) := by
    intro m c
    have : (single m c : R⸨X⸩) = single 0 c * single m 1 := by
      rw [HahnSeries.single_mul_single, zero_add, mul_one]
    rw [this, map_constant_mul_laurent_series, mul_sub]
  have h_loc_3844 : ∀ (m : ℤ) (c : R), ∀ p < m + n, (Φ (single m c) - single m c).coeff p = 0 := by
    intro m c p hp
    rw [h_loc_6107, HahnSeries.coeff_single_zero_mul, (hmono m).1 p hp, mul_zero]
  have hgen : ∀ t : ℕ, (t : ℤ) ≤ n → ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) →
      ∀ m < k + t, (Φ y - y).coeff m = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ k y hy m hm
      rw [HahnSeries.coeff_sub, (leading_coeff_preserved_by_unit_multiplier hΦ hy).1 m (by omega), hy m (by omega), sub_zero]
    | succ t ih =>
      intro ht k y hy m hm
      have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
        intro p hp
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
        split_ifs with h
        · rw [h, sub_self]
        · rw [hy p (by omega), sub_zero]
      have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
          (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
        rw [map_sub]; ring
      rw [hsplit, HahnSeries.coeff_add, h_loc_3844 k _ m (by push_cast at hm; omega),
        ih (by omega) (k + 1) _ hr m (by push_cast at hm; omega), add_zero]
  have h_mem_816 : ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) → ∀ m < k + n, (Φ y - y).coeff m = 0 := by
    intro k y hy m hm
    exact hgen n.toNat (by omega) k y hy m (by omega)
  refine ⟨h_mem_816 k y hy, ?_⟩
  have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
    intro p hp
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, sub_self]
    · rw [hy p (by omega), sub_zero]
  have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
      (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
    rw [map_sub]; ring
  rw [hsplit, HahnSeries.coeff_add, h_mem_816 (k + 1) _ hr (k + n) (by omega), add_zero, h_loc_6107,
    HahnSeries.coeff_single_zero_mul, (hmono k).2]
  ring

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.IntegerFinset_1
