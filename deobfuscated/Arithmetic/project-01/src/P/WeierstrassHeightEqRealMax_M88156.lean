module
public import P.TwoCubic_M22568

public section

namespace Corollaries_1

open Real WeierstrassCurve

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

private lemma weierstrass_conductor_bounds (hG : szpiro_growth_property) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal_1 W →
      ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) ∧
      (|W.Δ| : ℝ) ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) := by
  obtain ⟨C, hC⟩ := hG δ hδ
  refine ⟨max C 1, by positivity, fun W hΔ hW => ?_⟩
  have h := hC W hΔ hW
  have hN := (Real.rpow_pos_of_pos (weierstrass_conductor_pos W) (6 + δ)).le
  have hle : C * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) ≤ max C 1 * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  push_cast at h ⊢
  exact ⟨(le_max_left _ _).trans (h.trans hle),
    ((le_max_right _ _).trans h).trans hle⟩

private lemma negative_power_bound_of_growth {S C N δ : ℝ} (hS : 0 < S) (hC : 0 < C) (hN : 0 < N)
    (h : S ≤ C * N ^ (6 + 12 * δ)) :
    C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) ≤ S ^ (-(1 / 12 : ℝ)) := by
  have e : C ^ (-(1 / 12 : ℝ)) * N ^ (-(1 / 2 + δ)) =
      (C * N ^ (6 + 12 * δ)) ^ (-(1 / 12 : ℝ)) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    congr 2
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hS h (by norm_num)

private lemma weierstrass_bound_of_auxiliary_estimate (hA : sharp_szpiro_inequality) (hG : szpiro_growth_property) : two_cubic_sharp_szpiro_conjecture := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_conductor_bounds hG (by positivity : 0 < 12 * δ)
  refine ⟨log C / 12, fun W hΔ hW => ?_⟩
  have h_lt_1189 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (invariant_max_pos_of_discriminant_ne_zero W hΔ)
  have h_loc_13141 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h_loc_876 := hA _ h_loc_13141
  rw [weierstrass_height_eq_real_max] at h_loc_876
  have hN := weierstrass_conductor_pos W
  have hei_109 : 0 < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_pos_of_pos h_lt_1189 _
  have exh_100 : log (((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      log (curveArea_1 (W.map (Int.castRingHom ℂ))) := Real.log_le_log hei_109 h_loc_876
  rw [Real.log_rpow h_lt_1189] at exh_100
  have h_le_6265 := Real.log_le_log h_lt_1189 (hS W hΔ hW).1
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN] at h_le_6265
  unfold faltingsHeightInt_1
  nlinarith

private lemma sharp_szpiro_of_sharp_szpiro_and_growth (hR : two_cubic_hypothesis) (hP : sharp_szpiro_conjecture) (hG : szpiro_growth_property) :
    sharp_szpiro_conjecture_5 := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_conductor_bounds hG (by positivity : 0 < 12 * δ)
  refine ⟨(1 / 3) * C ^ (-(1 / 12 : ℝ)), by positivity, fun W hΔ hW => ?_⟩
  have h_lt_1189 : (0 : ℝ) < ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (invariant_max_pos_of_discriminant_ne_zero W hΔ)
  have key := negative_power_bound_of_growth h_lt_1189 hC (weierstrass_conductor_pos W) (hS W hΔ hW).1
  have hpos : 0 ≤ C ^ (-(1 / 12 : ℝ)) * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ)) := by positivity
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
    nlinarith

private lemma weierstrass_bound_of_dedekind_1 (hD : is_dedekind_bound) (hG : szpiro_growth_property) : discriminant_divisor_count_conductor_bound := by
  intro δ hδ
  obtain ⟨C, hC, hS⟩ := weierstrass_conductor_bounds hG (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D, hD'⟩ := hD (δ / 7) (by positivity)
  refine ⟨max D 0 * C ^ (δ / 7), fun W hΔ hW => ?_⟩
  have hn : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [← Nat.card_divisors hn]
  have hN := weierstrass_conductor_pos W
  have h1 := hD' W.Δ.natAbs
  have hcast : ((W.Δ.natAbs : ℕ) : ℝ) = |(W.Δ : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h7 : |(W.Δ : ℝ)| ≤ C * (weierstrass_conductor_1 W : ℝ) ^ (7 : ℕ) := by
    have := (hS W hΔ hW).2
    norm_num at this
    exact this
  have ten_101 : ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) ≤ C ^ (δ / 7) * (weierstrass_conductor_1 W : ℝ) ^ δ := by
    rw [hcast]
    calc |(W.Δ : ℝ)| ^ (δ / 7) ≤ (C * (weierstrass_conductor_1 W : ℝ) ^ (7 : ℕ)) ^ (δ / 7) :=
          Real.rpow_le_rpow (abs_nonneg _) h7 (by positivity)
      _ = C ^ (δ / 7) * (weierstrass_conductor_1 W : ℝ) ^ δ := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          congr 2
          push_cast
          ring
  have hnn : 0 ≤ ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := by positivity
  calc ((W.Δ.natAbs.divisors.card : ℕ) : ℝ) ≤ D * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) := h1
    _ ≤ max D 0 * ((W.Δ.natAbs : ℕ) : ℝ) ^ (δ / 7) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max D 0 * (C ^ (δ / 7) * (weierstrass_conductor_1 W : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left ten_101 (le_max_right _ _)
    _ = max D 0 * C ^ (δ / 7) * (weierstrass_conductor_1 W : ℝ) ^ δ := by ring

theorem sharp_szpiro_global_condition_of_bounds : sharp_szpiro_global_condition := fun hA hR hP hD hG =>
  ⟨weierstrass_bound_of_auxiliary_estimate hA hG, sharp_szpiro_of_sharp_szpiro_and_growth hR hP hG, weierstrass_bound_of_dedekind_1 hD hG⟩

end Corollaries_1
