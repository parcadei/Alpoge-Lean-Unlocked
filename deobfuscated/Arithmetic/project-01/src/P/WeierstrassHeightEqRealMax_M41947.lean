module
public import P.ArithmeticProjectorCondition_M22359

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real WeierstrassCurve

private lemma natural_inequality_mono_1 {ε K K' : ℝ} (h : NaturalInequalityAt_1 ε K) (hK : K ≤ K') : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma invariant_max_pos_of_discriminant_ne_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_contra h
  rw [not_lt] at h
  have h4 : W.c₄ = 0 := by
    have h3 : |W.c₄| ^ 3 ≤ 0 := (le_max_left _ _).trans h
    have : |W.c₄| ≤ 0 := by
      by_contra h'
      rw [not_le] at h'
      linarith [pow_pos h' 3]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have abv_100 : W.c₆ = 0 := by
    have : W.c₆ ^ 2 ≤ 0 := (le_max_right _ _).trans h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  apply hΔ
  have := W.c_relation
  rw [h4, abv_100] at this
  linarith

private lemma weierstrass_conductor_pos (W : WeierstrassCurve ℤ) : 0 < (weierstrass_conductor_1 W : ℝ) := by
  unfold weierstrass_conductor_1 integer_pair_size
  exact_mod_cast Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs <;> positivity

private lemma weierstrass_height_eq_real_max (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [complex_curve_height, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma weierstrass_height_cast (W : WeierstrassCurve ℤ) :
    max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [map_c₄, map_c₆, eq_intCast]
  push_cast
  rfl

private lemma epsilon_exponent_bounds (m : ℕ) {ε : ℝ} (hε : ε = 1 / (((szpiro_index_bound m : ℕ) : ℝ) + 1)) :
    0 < ε ∧ ε < 1 / 5 ∧ 6 / (1 - 5 * ε) ≤ 16 ∧
      (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * (1 / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h_loc_9582 : ε = 1 / (3 * (m : ℝ) + 8) := by
    rw [hε, szpiro_index_bound]
    push_cast
    ring
  have h1 : 1 - 5 * ε = (3 * (m : ℝ) + 3) / (3 * m + 8) := by
    rw [h_loc_9582]
    field_simp
    ring
  refine ⟨by rw [h_loc_9582]; positivity, ?_, ?_, ?_⟩
  · rw [h_loc_9582, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [h1, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [h1, h_loc_9582]
    field_simp
    ring

private lemma simplify_power_estimate {S K' N ε δ : ℝ} (hK : 1 ≤ K') (hN : 0 < N)
    (ha : 6 / (1 - 5 * ε) ≤ 16) (hδ : δ ≤ 1) (he : (1 + ε) * (6 / (1 - 5 * ε)) = 6 + 12 * δ)
    (h : S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) :
    S ≤ (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by
  have e : (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) =
      K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity), he,
      Real.mul_rpow (by norm_num) hN.le]
    ring
  have h1 : K' ^ (6 / (1 - 5 * ε)) ≤ K' ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK (by push_cast; linarith)
  have h2 : (36 : ℝ) ^ (6 + 12 * δ) ≤ 36 ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h3 : K' ^ 16 ≤ K' ^ 24 := pow_le_pow_right₀ hK (by norm_num)
  have h_lt_359 := Real.rpow_pos_of_pos hN (6 + 12 * δ)
  have h_le_8262 : 0 ≤ K' ^ (6 / (1 - 5 * ε)) := Real.rpow_nonneg (by linarith) _
  calc S ≤ 6 ^ 12 * (K' * (36 * N) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := h
    _ = 6 ^ 12 * (K' ^ (6 / (1 - 5 * ε)) * 36 ^ (6 + 12 * δ) * N ^ (6 + 12 * δ)) := by rw [e]
    _ ≤ 6 ^ 12 * (K' ^ 24 * 36 ^ 18 * N ^ (6 + 12 * δ)) := by
        gcongr
        exact h1.trans h3
    _ = (1296 * K' ^ 2) ^ 12 * N ^ (6 + 12 * δ) := by ring

private lemma inverse_power_le_of_size_bound {S B N δ : ℝ} (hS : 0 < S) (hB : 0 < B) (hN : 0 < N)
    (h : S ≤ B ^ 12 * N ^ (6 + 12 * δ)) :
    N ^ (-(1 / 2 + δ)) ≤ B * S ^ (-(1 / 12 : ℝ)) := by
  have e : (B ^ 12 * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) = B⁻¹ * N ^ (-(1 / 2 + δ)) := by
    have e1 : ((12 : ℕ) : ℝ) * (-(1 / 12 : ℝ)) = -1 := by norm_num
    have e2 : (6 + 12 * δ) * (-(1 / 12 : ℝ)) = -(1 / 2 + δ) := by ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hN.le, e1, e2, Real.rpow_neg_one]
  have hmono := Real.rpow_le_rpow_of_nonpos hS h (by norm_num : -(1 / 12 : ℝ) ≤ 0)
  rw [e] at hmono
  calc N ^ (-(1 / 2 + δ)) = B * (B⁻¹ * N ^ (-(1 / 2 + δ))) := by field_simp
    _ ≤ B * S ^ (-(1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hmono hB.le

theorem curve_ideal_finite_set_condition : period_lower_bound_of_abc_reduction := by
  intro hR hP hG K hK m W hΔ stable_subspace_of_commuting_span
  obtain ⟨hε0, h_le_8804, ha, he⟩ := epsilon_exponent_bounds m rfl
  have hK1 : (1 : ℝ) ≤ ((max (K (szpiro_index_bound m)) 1 : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h_loc_4785 : NaturalInequalityAt_1 (1 / (((szpiro_index_bound m : ℕ) : ℝ) + 1)) ((max (K (szpiro_index_bound m)) 1 : ℕ) : ℝ) :=
    natural_inequality_mono_1 (hK (szpiro_index_bound m)) (by exact_mod_cast le_max_left _ _)
  have h_loc_8218 := hG _ _ hε0 h_le_8804 hK1 h_loc_4785 W hΔ stable_subspace_of_commuting_span
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hδ1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hN := weierstrass_conductor_pos W
  have h_lt_1189 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (invariant_max_pos_of_discriminant_ne_zero W hΔ)
  have h_le_7875 := le_trans (Int.cast_le.mpr (le_max_left _ _)) h_loc_8218
  have hB := simplify_power_estimate hK1 hN ha hδ1 he h_le_7875
  have key := inverse_power_le_of_size_bound h_lt_1189 (by positivity) hN hB
  have hC : ((iterated_parameter_bound K m : ℕ) : ℝ) =
      3 * (1296 * ((max (K (szpiro_index_bound m)) 1 : ℕ) : ℝ) ^ 2) := by
    simp only [iterated_parameter_bound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h_lt_849 : (0 : ℝ) ≤ 1296 * ((max (K (szpiro_index_bound m)) 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [hC]
  constructor
  · have h_ne_zero_1093 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
      rw [map_Δ, eq_intCast]
      exact_mod_cast hΔ
    have h := hR _ h_ne_zero_1093
    rw [weierstrass_height_cast] at h
    nlinarith
  · intro L hL ω hω h_loc_968
    have h := hP _ L hL ω hω h_loc_968
    rw [weierstrass_height_eq_real_max] at h
    have := norm_nonneg ω
    nlinarith

end Corollaries_1
