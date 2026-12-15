module
public import P.DedekindConditionOfLocalHypotheses_M15260
public import P.HeightMulLe_M99787
public import P.LogRadicalLeOfSupportSubset_M30933
public import P.HeightAlgebraMap_M65979
public import P.ValuationAlgebraMap_M45196
public import P.ExistsSimpleRootExtension_M33373

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain Module Polynomial AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_le_one_of_is_integral_of_bounded (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem valuation_gap_outside_set {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : height_one_prime_support_condition S m z) {v : HeightOneSpectrum (𝓞 F)} (wed_100 : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v wed_100
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' has_independent_restrictions m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem dedekind_number_field_condition_41 : arithmetic_height_hypothesis_2 := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have prime_bound_le : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have h_ne_zero_246 : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) prime_bound_le
  have h_loc_11810 : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one prime_bound_le, hδ]
    ring
  have h_loc_13027 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← h_loc_11810, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) prime_bound_le this
  have h_loc_19762 : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ prime_bound_le]
    ring
  set T := S ∪ prime_support δ with hT
  have h_le_4695 : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v wed_100
    simp only [hT, Finset.mem_union, not_or] at wed_100
    by_contra h
    exact wed_100.2 ((mem_valuation_support_iff prime_bound_le).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v wed_100 h_mem_1658 => wed_100 (Finset.mem_union_left _ h_mem_1658)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v wed_100 e lie_bracket_eq_zero_of_ne
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v wed_100)) (valuation_le_one_of_is_integral_of_bounded v lie_bracket_eq_zero_of_ne))
  have h_loc_14649 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v wed_100
    rw [hξ, map_div₀, h_le_4695 v wed_100, div_one]
  have h_loc_23240 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v wed_100
    rw [h_loc_11810, map_div₀, h_le_4695 v wed_100, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have h_loc_6105 := three_point_valuation_estimate h_ne_zero_246 h_loc_13027 T m m r hm0 hm0 hr0
    (fun v wed_100 h => by
      rw [h_loc_14649 v wed_100] at h ⊢
      exact valuation_gap_outside_set hp₁ (hST v wed_100) h)
    (fun v wed_100 h => by
      rw [h_loc_14649 v wed_100] at h
      exact absurd (hsub v wed_100 e₁ he₁) (not_le.mpr h))
    (fun v wed_100 h => by
      rw [h_loc_23240 v wed_100] at h ⊢
      exact valuation_gap_outside_set hp₂ (hST v wed_100) h)
  have h_loc_15395 := ht_nonneg_of_number_field ξ
  have h_loc_22272 := ht_nonneg_of_number_field e₁
  have h_loc_18422 := ht_nonneg_of_number_field e₂
  have h_loc_19071 := finite_place_sum_nonneg S
  have hlo_200 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have level_ne_one : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have thr_100 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have h_le_5551 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left h_loc_15395 (by norm_num) thr_100
  have h_le_7795 : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using height_sub_le_1 ξ 1
  have h_le_3534 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) thr_100
  have h_le_7123 : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := height_sub_le_1 e₂ e₁
  have h_le_3913 : finite_prime_weight T ≤ finite_prime_weight S + 2 * ht δ :=
    le_trans (ideal_bound_union_le _ _) (by linarith [ideal_height_le_twice_height δ])
  have habc := hA F hd ξ h_ne_zero_246 h_loc_13027
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [h_loc_19762]
    linarith [ht_add_le e₁ (ξ * δ), height_mul_le_2 ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_lt_84 := abs_nonneg A
  nlinarith [mul_nonneg h_lt_84 h_loc_22272, mul_nonneg h_lt_84 h_loc_18422, mul_nonneg h_lt_84 h_loc_19071,
    mul_nonneg h_lt_84 hD]

end Corollaries_1
