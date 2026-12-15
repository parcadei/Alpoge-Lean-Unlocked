module
public import P.ExistsProjectiveChainExponent_M43376
public import P.FullTruncationEqProfile_M10489
public import P.BilinearDifferenceLeNormMulDist_M33987
public import P.UniformFamilyCardEstimate_M48898
public import P.PrimePowerGrowthEstimate_M70161
public import P.FinsetSumZero_M61436
public import P.FiniteImagePairComparison_M59559
public import P.TowerExponentialBound_M14274
public import P.NonnegOfInvariantApproximation_M63565
public import P.ExistsUniformWeightPowerBound_M38826
public import P.EntropyLeLogCardOfLoc_M03106
public import P.SevenLeScale_M02033
public import P.UniformBasisCoordinates_M47120
public import P.ExistsSubsetShiftOfNormLe_M47292
public import P.ExistsScaledComparisonMaps_M33698

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem valuation_matrix_norm_le_sqrt {K : Type} [Field K] (W : NormalizedMeasureAction K) {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : isi_100 (witt_lift_matrix_condition W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have h_mem_505 : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_loc_24996 : observable_relation (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := local_value_sq_eq (W := W) h_mem_505
  have h2 := pairing_eq_entropy_of_observable (W := W) hL h_loc_24996
  have h3 := local_value_sq_eq (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := abs_bilinear_form_le_1 (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W fun ω => f (X ω))
  have h_loc_6305 : isi_100 (witt_lift_matrix_condition W fun ω => f (X ω)) ≤ isi_100 (witt_lift_matrix_condition W X) := by
    rcases (matrix_norm_nonneg (witt_lift_matrix_condition W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact matrix_norm_nonneg _
    · nlinarith [le_abs_self (matrix_family_bilinear_form (witt_lift_matrix_condition W X) (witt_lift_matrix_condition W fun ω => f (X ω))), matrix_norm_nonneg (witt_lift_matrix_condition W X)]
  calc isi_100 (witt_lift_matrix_condition W fun ω => f (X ω)) ≤ isi_100 (witt_lift_matrix_condition W X) := h_loc_6305
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (matrix_norm_nonneg _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem val_div_pow_lt_pow_sub {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem valuation_condition_div_prime_pow {K : Type} [Field K] (W : NormalizedMeasureAction K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : characteristic_locus → ZMod (p ^ a)) : witt_lift_matrix_condition W (fun ω => (X ω).val / p ^ n') =
      witt_lift_matrix_condition W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (val_div_pow_lt_pow_sub hn _)] at h'
  exact h'

theorem FlatUltrafilterModel.InvariantPairApproximation.transport_pair_value (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.InvariantPairApproximation sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem filtration_polynomial_data (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : Tow_100 g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.InvariantPairApproximation sc ((q₀ : ℕ) ^ k) (t.trunc t.n).concatenate_intervals) (X : characteristic_locus → ZMod ((q₀ : ℕ) ^ k)), siegel_uniformization_1 X →
      matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨nat_matrix_to_real, h_loc_18930⟩ := PrimeBoundParameters.projective_chain_induction_estimate hR
  obtain ⟨cS, hS⟩ := tower_exponential_bound hH nat_matrix_to_real
  refine ⟨max cS 6, ?_⟩
  intro w sc g h_loc_2028 q₀ hq₀ Lp t height_comparison_of_auxiliary_hypotheses h_mem_156 k n' hn' h_arg_8066 hei_109 height_linear_forms_le J X hX
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_loc_5467 : FiniteMeasureScaleBounds 6 sc g := FiniteMeasureScaleBounds.mono (le_max_right _ _) h_loc_2028
  have h_loc_3603 : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact height_linear_forms_le
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    valuation_matrix_norm_le_sqrt _ hX (fun x => x.val / (q₀ : ℕ) ^ n') h_loc_3603
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := h_loc_5467.1.1
    have he0 : 0 ≤ sc.e := sc.ramification_index_pos.le
    have hz : (t.trunc t.n).concatenate_intervals = 0 := by
      funext m μ
      simp [ValuativeRankOneBounds.concatenate_intervals, Tow_100.trunc, h0]
    have hg := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w J hX
    have h_loc_19828 : profile_comparison sc.n (t.trunc t.n).concatenate_intervals (t.trunc t.n).concatenate_intervals = 0 := by
      rw [hz]; simp [profile_comparison]
    rw [h_loc_19828, sub_zero] at hg
    have hn2 : isi_100 (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have h_loc_6344 : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have h_mem_733 : isi_100 (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (matrix_norm_nonneg (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have polynomial_relation_iff : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right polynomial_relation_iff (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := h_loc_6344
    calc matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ isi_100 (J.Y X) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n') := abs_bilinear_form_le_1 _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul h_mem_733 h_loc_12245 (matrix_norm_nonneg _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) h_loc_18580.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have h_loc_11394 : FiniteMeasureScaleBounds cS sc g := FiniteMeasureScaleBounds.mono (le_max_left _ _) h_loc_2028
    have h_le_8796 : sc.T ^ 6 ≤ g.β := h_loc_5467.2.2.2.1
    have h_mem_2083 : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have h_mem_1528 : 0 ≤ sc.Y := by linarith [sc.seven_le_scale]
    have h_le_7 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg h_mem_1528 _)) hei_109
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, ExtendedLieSubalgebraData, coordinate_relation_set, h_loc_8030, hq, h_le_4045, hk, hT', hN1, hN2, hβ, lie_bracket_eq_zero_of_ne, h_loc_8506, hκ, h_le_4434, hω, hn, hlo,
      hY, h_loc_10516, hee, h_le_5658, h_mem_1613, height_bound_scaled_monomial, hnorm, h_arg_7904, J', hJ'⟩ :=
      hS w sc g h_loc_11394 q₀ hq₀ Lp t height_comparison_of_auxiliary_hypotheses hpos h_mem_156 k h_le_7 height_linear_forms_le
    subst hk
    subst hq
    have h_loc_11618 : 0 < L.n := h_le_4045 ▸ hpos
    have four_mul_sq_le_size : L.n ≤ n' := h_le_4045 ▸ hn'
    have h_loc_10335 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using h_loc_3603
    have h_loc_24386 : siegel_uniformization_1 (derivation_residue_set (L.M 0) (L.exi_138 0)) := L.uniform_basis_coordinates (Nat.zero_le _)
    have tan_101 : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have h_loc_9233 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) h_loc_10335
      exact_mod_cast Nat.pow_le_pow_right tan_101 (Nat.sub_le _ _)
    have h_loc_11553 : Loc fun ω =>
        (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := h_loc_24386.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have h_le_6023 := le_trans (entropy_le_log_card_of_loc h_loc_11553) h_loc_9233
    have h_loc_14065 := h_loc_18930 w sc sc' g Lp t L G₀ e₀ ε₀ h_loc_8030 hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne h_loc_11618 h_loc_10335 ExtendedLieSubalgebraData coordinate_relation_set hnorm n' four_mul_sq_le_size h_arg_8066 κ h_loc_8506
      hκ (fun k _ analytic_bound_of_normalizer_reduction => h_arg_7904 _ _ h_loc_11553 h_le_6023 _ _ _ (L.uniform_basis_coordinates analytic_bound_of_normalizer_reduction.le))
    obtain ⟨J₁, hJ₁⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w J hω hn hlo hY h_loc_10516 hee h_le_5658 h_mem_1613 height_bound_scaled_monomial
    have hst : (t.trunc t.n).concatenate_intervals = (t.trunc L.n).concatenate_intervals := by rw [h_le_4045]
    have trace_bound_of_entry_bounds := finite_image_pair_comparison w (hst ▸ J₁) J' hX h_loc_24386
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans h_loc_9233 h_loc_10516)
    rw [FlatUltrafilterModel.InvariantPairApproximation.transport_pair_value, hJ₁, hJ'] at trace_bound_of_entry_bounds
    rw [valuation_condition_div_prime_pow _ h_arg_8066 X]
    calc _ ≤ _ := trace_bound_of_entry_bounds
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [matrix_family_pairing_comm]; exact h_loc_14065) h_le_4434
      _ = 1 / sc.T := by field_simp; ring

end com_125
