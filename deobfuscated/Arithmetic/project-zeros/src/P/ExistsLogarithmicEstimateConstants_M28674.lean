module

public import P.IntervalIndexOfDyadicNeZero_M98043
public import P.TranslateCoordinatesBijective_M57399
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.UltrascalePowerBounds_M06661
public import P.ExistsLogScaleConstants_M93486
public import P.CardRepresentativeIndices_M88473
public import P.UltrascalePowerEstimate_M96223
public import P.UltrascaleModularBounds_M00699
public import P.UltrascaleBoundsAnti_M01033
public import P.ResidueConditionMono_M52460
public import P.DerivationVanishesOnGeneratedField_M27408
public import P.ComplexScaleEstimate_M29541
public import P.CardLeScaleRpow_M94006
public import P.PrimeParameterGrowthBound_M06913
public import P.ScaledLogSqLe_M92256
public import P.LinearCountLeLogCube_M84674
public import P.WtNonneg_M99748
public import P.FamilyCoordinateLeRank_M49100
public import P.ScaleRootCertificateLeOne_M60501

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

set_option maxHeartbeats 800000 in
theorem exists_logarithmic_estimate_constants (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∀ β₀ cr h_arg_738 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < h_arg_738 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ h_arg_738 * n →
    ∃ (h₀ M' h_arg_765 : ℕ), 1 ≤ M' ∧ ((exists_finite_rational_representatives (logarithmic_threshold_1 β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((h_arg_765 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h : ℝ), FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((h_arg_765 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ h_arg_9828 : ℝ)
        (S : RootScaleBounds w sc h η (logarithmic_threshold_1 β₀) r Φ (2 ^ eq) (2 ^ eq₁) h_loc_23096 ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), ResidueCellEstimate w sc (2 ^ eq) ((h_loc_23096 α).concatenate_intervals h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          h_arg_738 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (h_arg_738 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) → h_arg_9828 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        SquareCornerBounds S.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (h_arg_9828 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (ultrascale_encoding w sc h η r (Λ := Fin (exists_finite_rational_representatives (logarithmic_threshold_1 β₀) r h₀) × Fin M')
          (fun α => integer_scale_index η (logarithmic_threshold_1 β₀) r h₀ α.1) (fun s => h_arg_765 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨h_arg_11356, h_arg_5521, hP⟩ := specialization_growth_condition_1.exists_log_scale_constants hH
  obtain ⟨h_arg_6890, h_arg_310, intermediate_field_matrix_condition_8, intermediate_field_matrix_2, hL⟩ := specialization_growth_condition_1.exists_uniform_log_scale_constants hH
  obtain ⟨h_arg_4546, hF⟩ := specialization_growth_condition_1.ultrascale_modular_bounds (max h_arg_5521 h_arg_310 + 10 ^ 8)
  refine ⟨max h_arg_11356 (max h_arg_6890 h_arg_4546), 3, by norm_num, fun ce hce β₀ cr h_arg_738 hβ₀ h_loc_4690 h_loc_16502 h_arg_9136 => ?_⟩
  have h_le_1579 : h_arg_11356 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_3215 : h_arg_6890 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_3259 : h_arg_4546 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < logarithmic_threshold_1 β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, coordinate_field_const, h_le_822, hP'⟩ := hP ce h_le_1579 (logarithmic_threshold_1 β₀) h_arg_738 hβ h_arg_9136
  obtain ⟨extension_set_of_finset, hL'⟩ := hL ce h_le_3215
  obtain ⟨cF, hF'⟩ := hF ce h_le_3259
  refine ⟨intermediate_field_matrix_condition_8 * (CP + 1), by positivity, fun ϑ C' A'' cg theta_pos_1 => ?_⟩
  set K : ℕ := max h_arg_5521 h_arg_310 + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have matrix_differential_eq : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max coordinate_field_const (max (extension_set_of_finset * 2100) (max cF cg)) + 1 with h_mem_621
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨h_arg_4969, h_mem_1622, hS⟩ := specialization_growth_condition_1.ultrascale_power_estimate K cS ϑ (100 * (6 * A + 8)) B theta_pos_1
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := logarithmic_threshold_1 β₀ with h_arg_7427
  have h_le_5637 : β ≤ 1 / 500 := min_le_right _ _
  have h_le_1063 : β ≤ β₀ / 3 := min_le_left _ _
  have h_loc_21733 : coordinate_field_const ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have extension_size_le : extension_set_of_finset * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_loc_8472 : h_arg_5521 ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have h_le_2690 : h_arg_310 ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_arg_738 + CP + |a| + A + 1) with h_arg_9361
  obtain ⟨x₁, hx₁, hN⟩ := FinitePartition_4.log_power_product_bounds Λ ϑ (10 ^ 4 * (CP + 1)) theta_pos_1
  refine ⟨max (max h_arg_4969 x₁) 1, le_max_right _ _, fun x hx η hη complex_coordinates n hn hn' r Φ _ _ _ h_loc_23096 eq eq₁ G'
    h_arg_818 hrn hΦ hG' heq heq' h_arg_3235 h_arg_5714 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : h_arg_4969 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨h_le_655, h_loc_8515, h_arg_4011, h_loc_6995, h_arg_1053⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have h_le_42 : 0 < 1 / β := one_div_pos.mpr hβ
  have h_loc_19758 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have h_loc_124 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have h_loc_24617 := abs_nonneg C'
  have ha0 := abs_nonneg a
  have h_le_4055 : 10 ^ 6 / β₀ ≤ Λ := by
    rw [h_arg_9361]; linarith only [h_loc_19758, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have h_le_861 : 10 ^ 4 / β ≤ Λ := by
    rw [h_arg_9361]; linarith only [h_loc_124, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have h_loc_14277 : 10 ^ 4 * (|B| + |C'| + h_arg_738 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_arg_9361]; linarith only [h_loc_19758, h_loc_124]
  have h_le_2380 : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_arg_738 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_arg_9361]; linarith only [h_loc_124]
  have h_lt_1354 : 0 < 300 / β := div_pos (by norm_num) hβ
  have h_lt_325 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have exponential_coordinates : 10 ^ 4 ≤ Real.log x := by linarith only [h_loc_8515, h_loc_14277, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have h_le_4468 : 10 ^ 4 ≤ x := by linarith only [h_le_655, h_loc_14277, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have hPL : 3 * |B| + |C'| + h_arg_738 + 300 / β + 30 ≤ Real.log x := by
    have h_lt_15 : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [h_loc_8515, h_le_2380, h_lt_15, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have h_loc_8422 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_le_861, h_le_655]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have h_loc_8044 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have h_loc_2900 : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have matrix_polynomial_data_1 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have abv_100 := pow_nonneg h_lt_325 6
    nlinarith only [h1, h_arg_1053, abv_100, h_le_822]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have h_le_4618 : 10 ^ 4 ≤ (n : ℝ) := by linarith only [h_arg_4011, hn, h_loc_14277, hB0, h_loc_24617, ha0, h_arg_9136, h_le_822, matrix_differential_eq]
  have h_loc_19079 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have h_loc_1937 : (coordinates_of_weight_operator β r : ℝ) ≤ 60 * n / β + 1 := (FinitePartition_4.invariant_box_estimate_1 hβ h_le_5637 h_le_4468 h_loc_8422 hnx h_loc_19079).1
  have h_loc_9367 : (coordinates_of_weight_operator β r : ℝ) + 1 ≤ x ^ 2 := (FinitePartition_4.invariant_box_estimate_1 hβ h_le_5637 h_le_4468 h_loc_8422 hnx h_loc_19079).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [h_loc_19079, hnx, h_le_4468]
  have h_analytic_55 : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_lt_325)
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with h_arg_925
  have h_le_1949 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with h_arg_8395
  have h_loc_10688 : x ≤ Θ := h_loc_2900 b (by linarith only [ha0, matrix_differential_eq])
  have h_le_6814 : 10 ^ 4 ≤ Θ := le_trans h_le_4468 h_loc_10688
  have h_loc_12998 : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have h_le_5806 : 1 ≤ Θ := by linarith only [h_le_6814]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [val_151]
  have h_loc_24790 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := FinitePartition_4.ceil_le_twice_1 (one_le_pow₀ h_le_5806)
  have h_loc_4229 : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := FinitePartition_4.ceil_le_twice_1 (one_le_pow₀ (one_le_pow₀ h_le_5806))
  have h_loc_372 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := FinitePartition_4.ceil_le_twice_1 (one_le_pow₀ (one_le_pow₀ h_le_5806))
  have h_le_1597 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos h_loc_12998 _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos h_loc_12998 _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos h_loc_12998 _) _))
  have h_loc_23197 : ((exists_finite_rational_representatives β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    FinitePartition_4.finite_card_power_bound (w := coordinates_of_weight_operator β r) (c := Fintype.card Φ) h_le_4468 (by linarith only [matrix_differential_eq]) h_arg_925
      (by linarith only [ha0, matrix_differential_eq, hA₁]) h_loc_9367 h2h h_analytic_55 h_loc_24790 h_loc_4229 h_loc_372
  have h_le_369 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := h_loc_2900 (2 * A + 2) (by linarith only [matrix_differential_eq]); linarith only [this, valuation_condition_of_analytic_hypotheses, h_le_4055, h_le_655]
  have h_loc_14247 : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    FinitePartition_4.linear_count_le_log_cube (by linarith only [hPL, hB0, h_arg_9136, h_lt_1354]) (by linarith only [exponential_coordinates]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, h_le_1597, h_loc_23197, h_le_369, h_loc_14247, fun w sc h h_loc_16074 form_nonneg_of_mem => ?_⟩
  subst form_nonneg_of_mem
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [h_loc_22210])).trans h_loc_16074.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) < h := by linarith only [h_le_3732]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [matrix_differential_eq, hA₁]
  have h_le_3211 : A₁ + 2 ≤ b := by linarith only [ha0, matrix_differential_eq, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, matrix_differential_eq, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max h_arg_5521 h_arg_310))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, matrix_differential_eq, hA₁]
  have h_le_6294 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    complex_coordinates.trans (hmono _ _ (by linarith only [matrix_differential_eq]))
  have hW : (Fintype.card (AdmissibleScale Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((coordinates_of_weight_operator β r : ℝ) + 1) := by
    simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_896 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact FinitePartition_4.elliptic_relation_descent h_le_4468 h_analytic_55 hr1 h_loc_9367 (by linarith only [matrix_differential_eq, hA₁])
  obtain ⟨hSt, hlo_169⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (AdmissibleScale Φ β r))
    hxS h_loc_16074 hn hn' hb₀ h_le_3211 hab hη h_le_6294 h_loc_896
  obtain ⟨h_loc_22471, heF, h_loc_2794, h_le_5352, h_le_6472, h_le_4956, h_loc_4634, h_arg_10378, h_loc_19580, h_arg_10557⟩ :=
    hF' hx1 (specialization_growth_condition_1.ScaleStepHypotheses.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [h_le_4618])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with h_arg_1161
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_loc_3537
  set δ' : ℝ := x ^ (-(A₁ / 4)) with prime_measure_eq_3
  refine ⟨?_, fun E D R o ν U δ δ₁ h_arg_9828 S ζ h_loc_1940 hE hD hR ho hν hU hU' hδ hδ₁ hζ h_loc_2496 h_loc_25078 => ?_⟩
  · exact FinitePartition_4.log_scale_budget hrn h_le_4618 h_loc_22210 (Real.log_le_log (by linarith only [h_loc_22210]) h_loc_2794) hcg.le hSt.mul_log_height_le_dim
  set h_loc_22031 : ℝ := max h_arg_9828 0 with h_arg_2016
  obtain ⟨S', hS'⟩ := ExtendedRiemannHypothesis_1.Base.RootScaleBounds.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have h_loc_4414 : SquareCornerBounds S'.y (Inv_100.wei_100 fun α => (ζ α).toInv_100) (h_loc_22031 * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (h_loc_25078 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have h_le_7752 : η ≤ x⁻¹ := by
    refine complex_coordinates.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, matrix_differential_eq, hA₁])
  have h_mem_2192 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [h_le_4468])
  have h_le_3447 : η ≤ 1 := by linarith only [h_le_7752, h_mem_2192]
  have h_le_2958 : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (h_le_861.trans h_le_655)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact h_le_7752.trans h2
  have h_le_6257 : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_loc_16502 (by linarith only [h_le_4618])) h_arg_818
    have : 0 < r := by exact_mod_cast h1
    omega
  have h_le_2906 : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hlt_103.le
    rw [Real.log_rpow hx0]; nlinarith only [h_lt_325, matrix_differential_eq, hA₁]
  have h_loc_24881 : CutOutInWeight_1.FiniteScaleParameters h η β r k₀ := ⟨log_height_linear_family, hβ, by linarith only [h_le_5637], hlt_103, h_le_2958, h_le_6257, h_le_2906⟩
  have hxA : x ≤ x ^ (A₁ + 2) := h_loc_2900 _ (by linarith only [matrix_differential_eq, hA₁])
  have h_le_6399 : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [matrix_differential_eq, hA₁])
  have h_loc_1354 : (coordinates_of_weight_operator β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [h_loc_9367, h_le_6399]
  have h_le_6066 : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, h_le_861, h_le_655, hxA]
  have h_le_7584 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    LatticeLogBounds.exp_neg_floor_log_le (by linarith only [h_le_4468]) (by linarith only [matrix_differential_eq, hA₁]) hlt_103 h_le_3447
  have h_loc_4857 : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [h_loc_3537]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_562 : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [h_loc_4857]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have h_loc_2586 : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [h_loc_4857]; exact mul_le_mul h_analytic_55 hr1 (by positivity) (hxr _)
  have h_le_7709 : x * Real.sqrt M₀ ≤ Θ := FinitePartition_4.weighted_sum_le_of_margin h_le_4468 h_loc_562 h_loc_2586 (by linarith only [matrix_differential_eq, hA₁])
  have h_loc_22128 : (eq : ℝ) ≤ x ^ 2 := FinitePartition_4.le_sq_of_le_mul_log (by linarith only [exponential_coordinates]) matrix_polynomial_data_1 (Nat.cast_nonneg _) hnx heq'
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_loc_8304 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h_loc_5194).trans h_loc_22128
  have h_loc_21066 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := h_loc_8304.trans h_le_6399
  have h_le_1760 : δ' ≤ 1 / 100 := FinitePartition_4.rpow_neg_le_of_pow_le (by linarith only [h_le_4468]) (by linarith only [matrix_differential_eq, hA₁])
  have h_le_1799 : h_loc_22031 ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := FinitePartition_4.rpow_neg_le_of_pow_le (by linarith only [h_le_4618]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := FinitePartition_4.rpow_neg_le_of_pow_le (by linarith only [h_le_4468]) (by linarith only [matrix_differential_eq, hA₁])
    exact max_le (by linarith only [h_loc_2496, hnr, hx3]) zero_le_one
  have h_le_1465 : ∀ α, 0 ≤ RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => LogarithmicWeights.wt_nonneg _ hlt_103.le _ _ _
  have h_le_7449 := FinitePartition_4.sum_root_weights_bound h_loc_23096 (fun α j k => (S.bound_eq α j k).trans (ResidueLimits.scale_root_certificate_le_one _ _ _ _ _ _))
    (c := 1.9) hlt_103 h_le_3447 (by norm_num) (by norm_num) (h_loc_19079.trans hnx)
  have hS0 : 0 ≤ ∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => h_le_1465 α
  have h_loc_16694 : 5 + 2 * h_arg_738 ≤ x := by linarith only [h_loc_14277, h_le_655, hB0, h_loc_24617, ha0, h_le_822, matrix_differential_eq, h_arg_9136]
  have h_le_7158 : 5 + 2 * CP ≤ x := by linarith only [h_loc_14277, h_le_655, hB0, h_loc_24617, ha0, h_le_822, matrix_differential_eq, h_arg_9136]
  have h_le_3882 : 0 ≤ h * (∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_arg_738 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg log_height_linear_family.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg h_arg_9136.le log_height_linear_family.le) (Nat.cast_nonneg _)) (by positivity))
  have h_loc_24148 : h * (∑ α, RootEnumerationCertificate.wt (h_loc_23096 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_arg_738 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact LatticeSpanning.prime_parameter_growth_bound hx1 log_height_linear_family.le h_arg_9136.le hS0 h_le_7449 h_loc_2586 (by positivity) h_loc_8304 h_loc_1940 hE hnx h_loc_16694
      (FinitePartition_4.valuation_signed_sum_le h_le_4468 (by linarith only [matrix_differential_eq, hA₁]))
  obtain ⟨h_arg_2870, h_arg_3737, h_arg_5811⟩ := IntermediateFieldLog.derivation_vanishes_on_generated_field (Y := sc.Y) (w := coordinates_of_weight_operator β r) hβ h_arg_9136 hPL exponential_coordinates hn1 hrn h_loc_1937
    hG'' heq h_arg_3235 h_arg_5714 h_loc_16074.log_scale_le_3
  have h_le_3585 : eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h_arg_3235)
  obtain ⟨h_arg_9655, h_arg_7894, h_arg_8523, h_arg_14797⟩ := ComplexLogEstimate.complex_scale_estimate (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (h_arg_9828 := h_loc_22031) (eq := eq) (eA := eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n) matrix_differential_eq hA₁
    (by nlinarith only [hKA, matrix_differential_eq, hA₁]) (by nlinarith only [hKA, matrix_differential_eq, hA₁]) h_le_822 h_le_4468 hlt_103 complex_coordinates hn1 hnx h_lt_325 matrix_polynomial_data_1
    (h_loc_6995.trans hn) heq' h_le_3585 valuation_condition_of_analytic_hypotheses h2h (le_max_right _ _)
    (max_le h_loc_2496 (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨h_arg_9867⟩ := hP' (h_arg_11094 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (specialization_growth_condition_1.ScaleStepHypotheses.mono hx1 h_loc_21733 h_loc_8472 le_rfl hSt) h_loc_24881 h_loc_1354 h_le_6066 h_le_7584 S' ζ hζ h_loc_4414 hU hU'
    (by positivity) h_le_7709 (Real.rpow_nonneg (by linarith only [h_loc_22210]) _) le_rfl hrn h_loc_21066
    (Real.rpow_nonneg hx0.le _) h_le_1760 (Real.rpow_nonneg hx0.le _) h_le_1760 (le_max_right _ _) h_le_1799 h_loc_1940 hE
    h_le_3882 h_loc_24148 le_rfl (Real.sqrt_nonneg _) le_rfl h_arg_3235 h_arg_5714 h_arg_2870 h_arg_9655
  set eA : ℕ := eq₁ - 3 * coordinates_of_weight_operator β r - 9 * sc.n with h_mem_1801
  have h_loc_18486 : (Fintype.card (AdmissibleScale Φ β r × Fin N₂) : ℝ) = Fintype.card (AdmissibleScale Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_mem_1581 : (Fintype.card (AdmissibleScale Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [h_loc_18486]
    calc (Fintype.card (AdmissibleScale Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul h_loc_896 h_loc_24790 (Nat.cast_nonneg _) h_le_1949
      _ = 2 * Θ ^ 451 := by ring
  have h_le_6890 : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos h_loc_12998 _)
  have h_le_1110 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have h_le_5544 : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have h_le_722 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [h_le_6814, pow_nonneg h_le_1949 451]
  have h_loc_9454 : (Fintype.card (AdmissibleScale Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    h_mem_1581.trans (h_le_722.trans (pow_le_pow_right₀ h_le_5806 (by norm_num)))
  have h_loc_18436 : specialization_growth_condition_1.ScaleStepHypotheses ce extension_set_of_finset h_arg_310 B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (AdmissibleScale Φ β r × Fin N₂)) :=
    specialization_growth_condition_1.ScaleStepHypotheses.pow hx1 (by norm_num) h_loc_9454 (specialization_growth_condition_1.ScaleStepHypotheses.mono hx1 extension_size_le h_le_2690 le_rfl hSt)
  have h_loc_20239 : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast h_le_3585 : (eA : ℝ) ≤ eq).trans h_loc_22128
  obtain ⟨h_arg_1770, h_arg_13664⟩ := FinitePartition_4.dyadic_power_le_rpow (b := b) h_le_4468 (by linarith only [matrix_differential_eq]) (by linarith only [ha0, matrix_differential_eq, hA₁])
    h2h valuation_condition_of_analytic_hypotheses (h_loc_19079.trans hnx) h_loc_20239
  have h_le_7570 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos log_height_linear_family (by linarith only [h_loc_22210]))]
    nlinarith only [Real.exp_one_lt_d9, h_le_3732, h_loc_22210]
  have h_loc_22231 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    LatticeLogBounds.logarithmic_index_bound val_151 matrix_differential_eq (by linarith only [exponential_coordinates]) h_le_7570 hlo_169
  have h_loc_10838 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [h_le_6814]) (le_self_pow₀ h_le_5806 (by norm_num))
    rw [pow_succ]; nlinarith only [h_loc_4229, hY, pow_nonneg (pow_nonneg h_le_1949 2100) 300]
  obtain ⟨h_arg_3377, h_arg_9124, h_arg_6329⟩ := RealGrowth.card_le_scale_rpow h_le_6814 h_loc_22210 (Nat.le_add_left _ _) h_loc_19580 h_loc_4229 h_loc_372
  have h_le_348 : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    LatticeLogBounds.scaled_log_sq_le h_loc_22210 h_loc_2794 (by linarith only [exponential_coordinates]) matrix_differential_eq hlo_169
  have h_loc_5438 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right h_loc_20239 (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) h_loc_5194).trans h_le_6399)
  have h_lt_427 : ∀ p : AdmissibleScale Φ β r × Fin N₂, 0 ≤ RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η) :=
    fun p => LogarithmicWeights.wt_nonneg _ hlt_103.le _ _ _
  have h_ne_zero_1224 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => h_lt_427 p
  have h_le_2303 := FinitePartition_4.sum_root_weights_bound (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1)
    (fun p j k => (relation_action_and_interpolation_estimate.root_certificate_of_nonpos log_height_linear_family hlt_103 hβ (by linarith only [h_le_5637]) h_le_6257 h_le_2906 p.1).2.1 j k)
    (c := 1.8) hlt_103 h_le_3447 (by norm_num) (by norm_num) (h_loc_19079.trans hnx)
  have h_ne_zero_1044 : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have hlo_100 : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_loc_5194).trans h_loc_20239
  have h_loc_15862 : h * (∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (AdmissibleScale Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine LatticeSpanning.prime_parameter_growth_bound hx1 log_height_linear_family.le (by linarith only [h_le_822]) h_ne_zero_1224 h_le_2303 h_mem_1581 h_ne_zero_1044 hlo_100 h_loc_1940 hE hnx h_le_7158 ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, matrix_differential_eq, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [h_le_6814, pow_nonneg h_le_1949 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_3267 : 0 ≤ h * (∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (AdmissibleScale Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg log_height_linear_family.le h_ne_zero_1224) h_ne_zero_1044)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h_le_822]) log_height_linear_family.le) (Nat.cast_nonneg _)) (by positivity))
  have h_le_2563 : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg h_le_1949 _) (add_nonneg (Real.rpow_nonneg (by linarith only [h_loc_22210]) _)
      (Real.rpow_nonneg (by linarith only [h_loc_22210]) _))
  have h_le_7451 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [h_le_822]) (by positivity)
  have h_loc_23851 : h * (∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (AdmissibleScale Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) *
      (eA * Real.log 2) + h * Fintype.card (AdmissibleScale Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨h_arg_6259⟩ := hL' (h_arg_11094 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (h_arg_765 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 h_loc_18436 h_loc_24881 hrn h_le_6890 h_arg_1770 h_arg_13664 h_loc_22231
    h_le_1110 h_loc_10838 h_le_5544 h_arg_3377 h_le_348 h_arg_3737 h_arg_5811 h_loc_5438 (by omega) (pow_nonneg h_le_1949 _) le_rfl h_le_3267 h_loc_15862
    h_le_2563 h_arg_9124 h_le_7451 h_loc_23851 (Real.sqrt_nonneg _) h_arg_7894 h_arg_8523 h_arg_9867
  have h_loc_21424 := FinitePartition_4.integral_lift_estimate (by linarith only [intermediate_field_matrix_2]) (by linarith only [h_le_822]) h_loc_1940
    (by linarith only [h_le_4618] : (3 : ℝ) ≤ sc.n)
  have h_loc_19746 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := h_arg_14797.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have h_loc_19262 : matrix_sequence_bound_1.weighted_count_estimate h η r
      (fun α : Fin (exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => integer_scale_index η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (intermediate_field_matrix_condition_8 * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      matrix_sequence_bound_1.weighted_count_estimate h η r
      (fun α : Fin (exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => integer_scale_index η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (intermediate_field_matrix_condition_8 * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold matrix_sequence_bound_1.weighted_count_estimate
    have := mul_le_mul_of_nonneg_left h_loc_21424 (mul_nonneg log_height_linear_family.le (Nat.cast_nonneg (Fintype.card
      ((Fin (exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := RationalBoxApproximation.mono h_loc_19262 le_rfl h_arg_6329 h_loc_19746 h_arg_6259
  exact ⟨s'⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness
