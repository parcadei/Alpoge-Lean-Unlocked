module

public import P.NumField_Measure_M79877

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction.GaloisNumberFields

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inverse_sqrt_product_bound {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (h_loc_2841 : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at h_loc_2841
      simp at h_loc_2841
      linarith
    · exact_mod_cast h
  have h_le_4828 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [h_loc_2841]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have hlo_102 : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left h_le_4828 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have h_le_8559 : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) h_le_4828
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hlo_102)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem succ_le_log_of_scale_le (E : BlowupSequenceOpenCover L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.measure_scale_2 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.two_le_threshold; positivity) E.g.inv_sq_pos
  rw [le_div_iff₀ hN]
  unfold BlowupSequenceOpenCover.measure_scale_2 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem log_modulus_le {x e q₀ : ℝ} (hx : 1 ≤ x) (tangent_size_one_of_height_axioms : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem galois_displacement_estimate {iN cN Sf Pm d J sF L₀ Λ F X s BoundedPolynomialData CartierOperator eventual_branched_fiber_bound has_maximal_galois_displacement B : ℝ} (nonnegative_scale_3 : 0 ≤ iN) (hle_103 : 0 < cN)
    (h_finite_53 : Sf ≤ d * J * sF) (blo_104 : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ has_maximal_galois_displacement) (hd : 0 ≤ d) (h_ne_zero_556 : 0 ≤ L₀)
    (h_lt_952 : L₀ ≤ Λ) (h_ne_zero_619 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (h_loc_542 : Pm = F * s * BoundedPolynomialData) (hs0 : 0 ≤ s)
    (hs : s ≤ eventual_branched_fiber_bound) (h_arg_10487 : 0 ≤ BoundedPolynomialData) (h_ne_zero_248 : BoundedPolynomialData ≤ CartierOperator) (hfin : X ^ 2 * CartierOperator * d * Λ * has_maximal_galois_displacement ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ eventual_branched_fiber_bound * B := by
  have hF0 : 0 ≤ F := h_ne_zero_619.trans hsF
  have h_loc_24386 : 0 ≤ X := hF0.trans hF
  have h_loc_12586 : 0 ≤ eventual_branched_fiber_bound := hs0.trans hs
  have h_le_1703 : 0 ≤ CartierOperator := h_arg_10487.trans h_ne_zero_248
  have h_ne_zero_368 : 0 ≤ has_maximal_galois_displacement := le_trans (mul_nonneg nonnegative_scale_3 (inv_nonneg.2 hle_103.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [h_loc_542]; exact mul_nonneg (mul_nonneg hF0 hs0) h_arg_10487
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_finite_53 (mul_nonneg hle_103.le hP0)) nonnegative_scale_3
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [blo_104]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * eventual_branched_fiber_bound * CartierOperator := by
    rw [h_loc_542]
    have h4 : F * s * BoundedPolynomialData ≤ F * eventual_branched_fiber_bound * CartierOperator :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) h_ne_zero_248 h_arg_10487 (mul_nonneg hF0 h_loc_12586)
    have h5 : sF * (F * s * BoundedPolynomialData) ≤ F * (F * eventual_branched_fiber_bound * CartierOperator) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) h_arg_10487) hF0
    have abv_100 : F * (F * eventual_branched_fiber_bound * CartierOperator) ≤ X * (X * eventual_branched_fiber_bound * CartierOperator) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF h_loc_12586) h_le_1703)
        (mul_nonneg (mul_nonneg hF0 h_loc_12586) h_le_1703) h_loc_24386
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ has_maximal_galois_displacement * (d * Λ * (X ^ 2 * eventual_branched_fiber_bound * CartierOperator)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left h_lt_952 hd) h3 (mul_nonneg h_ne_zero_619 hP0)
      (mul_nonneg hd (h_ne_zero_556.trans h_lt_952))) (mul_nonneg (mul_nonneg hd h_ne_zero_556) (mul_nonneg h_ne_zero_619 hP0)) h_ne_zero_368
  have h_loc_9582 : has_maximal_galois_displacement * (d * Λ * (X ^ 2 * eventual_branched_fiber_bound * CartierOperator)) = eventual_branched_fiber_bound * (X ^ 2 * CartierOperator * d * Λ * has_maximal_galois_displacement) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ eventual_branched_fiber_bound * (X ^ 2 * CartierOperator * d * Λ * has_maximal_galois_displacement) := h7.trans h_loc_9582.le
    _ ≤ eventual_branched_fiber_bound * B := mul_le_mul_of_nonneg_left hfin h_loc_12586

theorem weighted_degree_bound {iN pre_100 d preserves_product_and_polynomial T Z y Pm F X s BoundedPolynomialData CartierOperator eventual_branched_fiber_bound B : ℝ} (h_le_6831 : 0 ≤ iN) (nonnegative_scale_3 : iN ≤ 1) (h_ne_zero_221 : 0 ≤ pre_100)
    (h_mem_2316 : pre_100 ≤ Z) (hd : 0 ≤ d) (h_le_8301 : 0 ≤ preserves_product_and_polynomial) (h_loc_8746 : preserves_product_and_polynomial ≤ Z) (map_zeta_ratio : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (h_loc_542 : Pm = F * s * BoundedPolynomialData) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ eventual_branched_fiber_bound) (h_arg_10487 : 0 ≤ BoundedPolynomialData)
    (h_ne_zero_248 : BoundedPolynomialData ≤ CartierOperator) (hfin : X * CartierOperator * d * y ≤ B) :
    iN * (pre_100 * (d * (preserves_product_and_polynomial * (T⁻¹ * Pm)))) ≤ eventual_branched_fiber_bound * B := by
  have h_diff : 0 < Z := by linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_loc_12586 : 0 ≤ eventual_branched_fiber_bound := hs0.trans hs
  have h_le_1703 : 0 ≤ CartierOperator := h_arg_10487.trans h_ne_zero_248
  have hP0 : 0 ≤ Pm := by rw [h_loc_542]; exact mul_nonneg (mul_nonneg hF0 hs0) h_arg_10487
  have h_loc_542 : Pm ≤ X * eventual_branched_fiber_bound * CartierOperator := by
    rw [h_loc_542]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) h_ne_zero_248 h_arg_10487 (mul_nonneg (hF0.trans hF) h_loc_12586)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ adj_101, inv_mul_eq_div, le_div_iff₀ h_diff]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 h_diff.le) hy
  have h_loc_8855 : 0 ≤ T⁻¹ := inv_nonneg.2 adj_101.le
  have h1 : iN * (pre_100 * (d * (preserves_product_and_polynomial * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul nonnegative_scale_3 (mul_le_mul h_mem_2316 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_loc_8746
      (mul_nonneg h_loc_8855 hP0)) hd) (mul_nonneg hd (mul_nonneg h_le_8301 (mul_nonneg h_loc_8855 hP0))) h_diff.le)
      (mul_nonneg h_ne_zero_221 (mul_nonneg hd (mul_nonneg h_le_8301 (mul_nonneg h_loc_8855 hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * eventual_branched_fiber_bound * CartierOperator)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left h_loc_542 hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * eventual_branched_fiber_bound * CartierOperator)) = eventual_branched_fiber_bound * (X * CartierOperator * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ eventual_branched_fiber_bound * B := mul_le_mul_of_nonneg_left hfin h_loc_12586

end ExtendedRiemannHypothesis_1.GaloisPlaceAction.GaloisNumberFields

end
