import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace exceptional_place_bound

lemma non_102 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma abs_102 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := non_102 w m
  have hn := non_102 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma map_101 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (theta_coordinate_products t).map f = theta_coordinate_products (f t) := by
  simp [theta_coordinate_products, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma short_vector_bound_eq_one (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma eva_107 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (wed_100 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have even_theta_relations_of_arithmetic_data : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have h_loc_2374 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_le_5982 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra eva_108
  have h_lt_964 : O.valuation (t : L) < 1 := lt_of_le_of_ne h_le_5982 eva_108
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) h_lt_964
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) wed_100
  rw [h_loc_2374, h2] at h3
  exact lt_irrefl _ h3

lemma cub_100 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma app_100 {a ap K C0 B L zero_free_polydisc_iff_ring_bifiltration : ℝ} (hap : ap = max a 0) (h_arg_7990 : 0 ≤ zero_free_polydisc_iff_ring_bifiltration)
    (hps : zero_free_polydisc_iff_ring_bifiltration ≤ K + 3 * L) (h_loc_15676 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hei_109 : 3 * L - C0 ≤ a * zero_free_polydisc_iff_ring_bifiltration + B) : False := by
  have h_le_1616 : 0 ≤ ap := hap ▸ le_max_right _ _
  have spe_100 : a * zero_free_polydisc_iff_ring_bifiltration ≤ ap * (K + 3 * L) :=
    calc a * zero_free_polydisc_iff_ring_bifiltration ≤ ap * zero_free_polydisc_iff_ring_bifiltration := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_arg_7990
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_le_1616
  nlinarith

end exceptional_place_bound

theorem integral_valuation_estimate : number_field_valuation_hypothesis_6 := by
  intro h_le_7967 h_le_2196 hne_107 local_measure_eq h_le_5627 h_loc_4848 a ha b B hF
  obtain ⟨R, hlo_118, h_le_6475⟩ := local_measure_eq
  obtain ⟨c, t₀, hc0, h_loc_18941⟩ := h_le_5627
  set ap := max a 0 with hap
  have h_lt_1064 : ap < 1 := max_lt ha one_pos
  have h_le_1616 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with analytic_geometry
  have h_lt_936 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have h_loc_6798 : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_le_843 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have exc_101 : t₀ ≤ t := by omega
  have h_loc_6864 : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_loc_15676 : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [h_loc_6864]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have orbit_height : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', h_ne_zero_1146, hb'⟩, habs, h_loc_1563, h_le_2133⟩ := h_loc_4848 t a' h_le_843 rfl
  have h_loc_20130 : (13 : ℤ) ≤ t := by exact_mod_cast h_le_843
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have first_period_eq : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have lie_103 : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) first_period_eq.ne')
  have form_nonneg_of_mem : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') first_period_eq.ne'
  have h_loc_11561 : ThetaValueCompatibility (1 + 1) (theta_coordinate_products (t : ℤ)) N := by
    intro κ _ h_loc_9360
    rw [exceptional_place_bound.map_101]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at h_loc_9360
    obtain ⟨abv_100, hp⟩ := mul_ne_zero_iff.1 h_loc_9360
    simp only [eq_intCast, Int.cast_natCast]
    exact (hne_107 κ (t : κ) abv_100).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
      (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, h_le_7875⟩ := h_le_7967 ℚ n form_nonneg_of_mem
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * paired_integrals_eq_diagonal ((C ((t : ℚ) / c) * (X - 1)).map σ) ((theta_coordinate_products (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at h_loc_1563
      norm_num at h_loc_1563
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, exceptional_place_bound.map_101]
      simp only [map_div₀, map_natCast]
      exact h_loc_18941 t exc_101
  have exh_100 : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (theta_coordinate_products (t : ℤ)) →
        valuation_subring_derivation_condition O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → valuation_subring_derivation_condition O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := h_le_6475 (t : ℤ) L D O x y orbit_height hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun wed_100 => h.2 (exceptional_place_bound.eva_107 O t h_le_843 a' rfl wed_100)⟩
  obtain ⟨A, hA, hlo_168, hei_109⟩ := h_le_2196 ℚ 1 R (theta_coordinate_products (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) lie_103 hlo_118 h_loc_11561 h_ne_zero_1146 hb' hp exh_100
  have hS' : ∀ w ∉ S, GoodReduction_1 2 A w.1 := by
    intro w hw
    obtain ⟨eval2_smul_of_is_homogeneous, h_mem_1975⟩ := exceptional_place_bound.abs_102 w (small 2) M (hS w hw)
    have h_loc_12147 := eval2_smul_of_is_homogeneous
    have height_ratio_le : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast height_ratio_le
    rw [hq] at eval2_smul_of_is_homogeneous
    have h_loc_20323 := (exceptional_place_bound.abs_102 w 78 q eval2_smul_of_is_homogeneous).1
    have h_loc_18032 := exceptional_place_bound.abs_102 w 6 13 (by norm_num at h_loc_20323 ⊢; exact h_loc_20323)
    have mem_base_of_mem_dvr_localizations : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_loc_18032.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, h_loc_18032.1, mem_base_of_mem_dvr_localizations, h_mem_1975]; norm_num
    rw [Int.cast_natCast] at h_loc_12147
    exact hlo_168 w hN1 h_loc_12147
  have h_loc_2306 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := hei_109 _ h_loc_2306
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, exceptional_place_bound.short_vector_bound_eq_one,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_le_6537 : (13 : ℝ) ≤ t := by exact_mod_cast h_le_843
  have h_le_4149 : (0 : ℝ) < t := by linarith only [h_le_6537]
  have mat_106 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have h_loc_9582 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 h_loc_1563
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at h_loc_9582 ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_le_4149.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have h_lt_54 : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨h_arg_7817, h_le_4610⟩ := exceptional_place_bound.cub_100 h_le_6537
  have hps : finite_place_set_weight (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := h_le_7875
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos h_lt_54 h_arg_7817),
      Real.log_mul h_lt_54.ne' h_arg_7817.ne'] at h
    rw [hK]; linarith only [h, h_le_4610]
  rw [mat_106, sub_zero] at hb
  exact exceptional_place_bound.app_100 hap hS0 hps h_loc_15676
    (by linarith only [hb, h_le_2133, hlg, analytic_geometry])

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
