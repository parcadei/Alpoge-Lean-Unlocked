module
public import P.SpecializedRootHeightBound_M59607
import P.LogHeightBaseChange_M06849

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module PowerSeries Height

private def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma weierstrass_index_pos (k : ℕ) : 0 < weierstrass_index k := by
  unfold weierstrass_index
  positivity

private lemma log_weierstrass_index (k : ℕ) : log (weierstrass_index k : ℝ) = 2 ^ k * log 2 := by
  unfold weierstrass_index
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma log_le_of_weierstrass_index_le {k p : ℕ} (hp : weierstrass_index k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (weierstrass_index k : ℝ) := by exact_mod_cast weierstrass_index_pos k
  have hle : (weierstrass_index k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_weierstrass_index]
  exact Real.log_le_log hpos hle

private lemma large_prime_log_lower_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : weierstrass_index 160 ≤ p := hp
  have h1 := log_le_of_weierstrass_index_le hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma height_algebra_map_2 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have weierstrass_root_parameters : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have exh_100 : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← weierstrass_root_parameters, w_arith.AnalyticHypotheses.log_height_base_change_1]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, exh_100, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma j_invariant_base_change {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : jInv_1 (W.baseChange L) = algebraMap F L (jInv_1 W) := by
  rw [jInv_1, jInv_1, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma valuation_special_j_of_six_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (abv_100 : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have h_le_4976 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h_le_6874 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact abv_100
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm h_le_4976 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h_le_6874) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, abv_100, h2]
  simp

private lemma order_j_product_near_special_j {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (abv_100 : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (h_loc_8553 : w.valuation L (j - j₀) < 1) : finite_place_order w (j * (j - 1728)) = finite_place_order w (j - j₀) := by
  have h1728 := valuation_special_j_of_six_unit w abv_100
  rcases hj0 with rfl | rfl
  · have nonvanishing_on_closed_ball_of_frequently : w.valuation L j < 1 := by simpa using h_loc_8553
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact nonvanishing_on_closed_ball_of_frequently), h1728]
    simp only [finite_place_order, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have nonvanishing_on_closed_ball_of_frequently : w.valuation L (j - 1728) < 1 := by simpa using h_loc_8553
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact nonvanishing_on_closed_ball_of_frequently), h1728]
    simp only [finite_place_order, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma mul_order_le_of_valuation_le_pow_1 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * finite_place_order w s ≤ finite_place_order w z := by
  have h_loc_12225 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact h_loc_12225 (le_antisymm (h0 ▸ h) zero_le)
  have exh_100 := (WithZero.log_le_log h_loc_12225 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at exh_100
  simp only [finite_place_order]
  linarith

private lemma local_expansion_height_bound {L : Type} [Field L] [NumberField L] (h_le_3214 : number_field_integrality_condition_21)
    (h_loc_24243 : number_field_discriminant_condition_5) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧ matrix_orbit_condition (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : bivariate_height_bound_1 H P) (h_mem_816 : bivariate_modular_condition p M P)
    (eva_108 : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (finite_place_order w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (h_le_3214 L _ S eva_108)
  obtain ⟨j₀, u, φ, h_loc_2456, h_exists_154, abv_100, h_loc_8553, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := h_loc_2456
    · exact Or.inr h.1
    · exact Or.inl h.1
  have height_ratio_le := h_mem_816 L j₀ u φ h_loc_2456 h_exists_154
  have com_102 := h_loc_24243 L w P H M j₀ φ j j' hP height_ratio_le hint h_loc_8553 hcong
  have h_loc_11950 := mul_order_le_of_valuation_le_pow_1 w M eva_108 com_102
  rw [order_j_product_near_special_j w j j₀ abv_100 hj0 h_loc_8553]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast h_loc_11950

private lemma small_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have exh_100 : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_le_909 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have h_loc_12444 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at exh_100 ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma large_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have exh_100 : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have hlo_200 : 0 ≤ l := le_trans (by positivity) hl
  have exc_100 : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have h_loc_12444 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right exc_100 hlo_200
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have h_le_2079 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma logarithmic_error_le_cube (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have hlo_200 : 0 ≤ l := le_trans (by positivity) hl
  have exh_100 : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) hlo_200
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma valuation_six_of_product_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have abv_100 : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm abv_100 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem dedekind_number_field_estimate_9 : dedekind_number_field_condition_52 := by
  intro h_loc_11784 hAC h_mem_1609 h_mem_1466 h_arg_1126 h_le_3214 h_le_3861 h_loc_200 h_arg_8497 h_loc_24243 hCB h_loc_15807 analytic_condition_12 h_loc_1282 h_loc_5310 h_loc_6884 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases h_loc_18716 : ht (jInv_1 W) ≤ log p ^ 3
  · exact Or.inl h_loc_18716
  right
  have hl := large_prime_log_lower_bound hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have five_le_prime_1 : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, h_loc_8252, hBc, h_loc_12674⟩ := h_arg_8497 hAC h_le_3861 h_loc_200 p hp hpc
  obtain ⟨A, valuation_test_element, h_loc_13737, hAv, hAB⟩ := analytic_condition_12 hAC h_mem_1609 h_mem_1466 h_le_3861 h_loc_200 hCB h_loc_15807 p B hp hpc hB0 h_loc_8252
  clear hpc
  have mul_map_div_of_fixed : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (jInv_1 W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp h_loc_18716]
  have h_loc_15441 : jInv_1 (W.baseChange L) = algebraMap F L (jInv_1 W) := j_invariant_base_change W
  have h_loc_17728 : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_loc_23651 : ht (algebraMap F L (jInv_1 W)) = ht (jInv_1 W) := height_algebra_map_2 F L (jInv_1 W)
  have h_le_5765 : ht (weierstrass_point_value (W.baseChange L) p T) ≤ ht (jInv_1 W) + 100 * log p := by
    have := h_loc_11784 L (W.baseChange L) p T h_loc_17728 hp five_le_prime_1 hT
    rwa [h_loc_15441, h_loc_23651] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), prime_j_condition p j₀ u ∧
      matrix_orbit_condition (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (jInv_1 W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (weierstrass_point_value (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (jInv_1 W) - j₀)) ≤
          w.valuation L (algebraMap F L (jInv_1 W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := h_arg_1126 F L W p T w ξ hΔ hp five_le_prime_1 hT hξ (hS w hw)
    rw [h_loc_15441] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, valuation_six_of_product_unit w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (finite_place_order w (algebraMap F L (jInv_1 W * (jInv_1 W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (finite_place_order w (algebraMap F L (jInv_1 W) *
        (algebraMap F L (jInv_1 W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have exists_weighted_homogeneous_monic_relation : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_mem_2233 : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → bivariate_height_bound_1 H P → bivariate_modular_condition p M P →
      MvPolynomial.aeval ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (finite_place_order w (algebraMap F L (jInv_1 W) * (algebraMap F L (jInv_1 W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (jInv_1 W) + (ht (jInv_1 W) + 100 * log p))) / M := by
    intro P M D H hM hH h_loc_13041 hPc h_mem_1051 eva_108
    have shifted_commutator_sandwich_eq_zero := local_expansion_height_bound h_le_3214 h_loc_24243 p M H P _ _ S hS' hPc h_mem_1051 eva_108
    have mul_106 := h_loc_6884 L P D H (algebraMap F L (jInv_1 W)) (weierstrass_point_value (W.baseChange L) p T) hH h_loc_13041 hPc
    rw [h_loc_23651] at mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have scaled_product_le_scaled_sq : ht (MvPolynomial.aeval
        ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (jInv_1 W) + (ht (jInv_1 W) + 100 * log p)) :=
      mul_106.trans (by nlinarith [h_le_5765])
    rw [div_le_div_iff₀ exists_weighted_homogeneous_monic_relation hMr]
    nlinarith [mul_le_mul_of_nonneg_left scaled_product_le_scaled_sq exists_weighted_homogeneous_monic_relation.le]
  have h_le_2249 : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := h_loc_8252 i; omega
  have hle_101 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have hle_122 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases h_mem_1702 : MvPolynomial.aeval ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] B = 0
  · by_cases h_loc_7099 : MvPolynomial.aeval
        ![algebraMap F L (jInv_1 W), weierstrass_point_value (W.baseChange L) p T] A = 0
    · exfalso
      have h_mem_2516 : bivariate_height_bound_1 ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, eq_zero_of_rat_mul_integral, pairing_sub_left, hfz⟩ := h_loc_5310 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) hle_122 hAB valuation_test_element
        (fun i => (h_le_2249 i).trans (by norm_num)) h_loc_13737 h_mem_2516
      have h_loc_7991 := hfz L _ _ h_loc_7099 h_mem_1702
      have h_inj_66 : Polynomial.aeval (jInv_1 W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact h_loc_7991
      have scaled_root_bound := h_loc_1282 F f (jInv_1 W) eq_zero_of_rat_mul_integral h_inj_66
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr eq_zero_of_rat_mul_integral
      have h_lt_710 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have exh_100 := Real.log_le_log h_lt_710 pairing_sub_left
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at exh_100
      push_cast at exh_100
      have := logarithmic_error_le_cube (log p) hl
      norm_num at this exh_100
      linarith [not_le.mp h_loc_18716]
    · refine (h_mem_2233 A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) hle_122 valuation_test_element h_loc_13737 hAv h_loc_7099).trans ?_
      rw [Real.log_pow]
      push_cast
      have := large_degree_height_estimate (ht (jInv_1 W)) (log p) hl hpos
      linarith
  · refine (h_mem_2233 B (10 ^ 9) 99999 _ (by norm_num) hle_101 h_le_2249 hBc h_loc_12674 h_mem_1702).trans ?_
    rw [Real.log_pow]
    push_cast
    have := small_degree_height_estimate (ht (jInv_1 W)) (log p) hl hpos
    linarith

end

end Corollaries_1
