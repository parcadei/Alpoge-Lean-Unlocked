module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma constant_coeff_map_3 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma derivative_map_1 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma weierstrass_equation_map (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : satisfies_weierstrass_equation W P) : satisfies_weierstrass_equation (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constant_coeff_map_3, h1], by simp [constant_coeff_map_3, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma weierstrass_series_eval_map (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (weierstrass_series_eval_1 W P) = weierstrass_series_eval_1 (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [weierstrass_series_eval_1, map_C, h2, h3]

private lemma map_weierstrass_series_relation (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : formal_curve_condition W P φ) : formal_curve_condition (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [constant_coeff_map_3, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← derivative_map_1, ← derivative_map_1, weierstrass_series_eval_map] at this
  exact this

end Map

private lemma map_rat_cast_map_int_cast (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma norm_coeff_div_le {a : ℕ → ℤ} (ha : admissible_coefficients a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h_loc_24654 : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard h_loc_24654 (Real.sqrt_nonneg _) hn'.le

private lemma has_sum_integer_q_series {a : ℕ → ℤ} (ha : admissible_coefficients a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (integer_q_series a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (norm_coeff_div_le ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, integer_q_series]
  exact hs.hasSum

theorem complex_weierstrass_polynomial_relation : singular_curve_condition := by
  intro h_arg_5077 h_mem_2554 h_arg_2918 h_loc_1905 h_arg_921 h_loc_17475 W L a h_arg_6154 hL ha
  have h_le_170 : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, h_le_3446⟩ := h_arg_5077 W _ h_le_170 (h_mem_2554 W a ha)
  have hPc := weierstrass_equation_map (Int.castRingHom ℂ) W hP
  have h_loc_15378 := map_weierstrass_series_relation (Rat.castHom ℂ) _ h_le_3446
  rw [WeierstrassCurve.map_map, map_rat_cast_map_int_cast, map_rat_cast_map_int_cast,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at h_loc_15378
  obtain ⟨Q, hQ, h_le_6758, h_le_6457⟩ :=
    h_arg_2918 _ L hL _ (integer_q_series a) h_loc_15378.1 (has_sum_integer_q_series (h_loc_17475 W a ha))
  have h_loc_16003 := ((h_loc_1905 ℂ _).2 Q _ _ _ hQ hPc h_le_6758 h_loc_15378)
  have h_loc_3705 : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((h_loc_16003 (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : satisfies_weierstrass_equation (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← h_loc_3705]
    exact hQ
  have h_le_3344 : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (h_arg_921 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [h_le_6457] with q hq
  rw [h_le_3344] at hq
  simpa [coeff_map] using hq

end Corollaries_1
