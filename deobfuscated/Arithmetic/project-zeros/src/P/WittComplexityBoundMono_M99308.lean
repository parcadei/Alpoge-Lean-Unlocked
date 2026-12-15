module
public import P.FiniteMeasureScaleBounds_M03453
public import P.SeparatedScaleBounds_M23067
public import P.PlaceParameterEstimate_M22294
public import P.UpInjective_M45275
public import P.WeightedFiberEstimateAdd_M61051
public import P.PadicApproximationEstimate_M31082
public import P.SiegelUniformizationCoordinate_M48199
public import P.NormKroneckerEqMul_M72247
public import P.InversePowerScaleBounds_M83755

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteSetMeasure_5

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.configuration_space

section Aux

variable {w : com_125.FlatUltrafilterModel}

private theorem witt_complexity_bound_mono_1 {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {R R' o o' : ℝ} (h : wit_102 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : wit_102 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem residue_moment_scale_estimate {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, ResidueCellEstimate w sc (q α) (st α)) (hζ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    cartier_image_condition (Inv_100.wei_100 fun α => (ζ α).toInv_100) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := com_125.siegel_uniformization_coordinate_3 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.hundred_le_thirtieth_power; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.WeightedFiberEstimate x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have exists_square_parameter_configuration : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), zero_box_add_1]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, zero_box_add_1]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, box_zero_eq_top]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have harnack_imaginary_part : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have h_loc_2287 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have computability_principle_3 := hinv ((b : ℝ) - 1) (by linarith)
    have h_le_8061 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_le_7376 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_loc_13567 : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_le_6021 : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_loc_7283 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration.weighted_fiber_estimate_add (w := w) sc.ω hS h_loc_13567 hRb h_le_6021 h_loc_7283 hΛ hxa hyb
    refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have h_le_7632 : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := relation_finset_sum (r := rel) hbase exists_square_parameter_configuration (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (h_loc_2770 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem combined_scale_error_bound_2 {sc : RationalUltrascale} {M : ℝ} (h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T) (lift_compatibility_1 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (hle_120 : sc.T ≤ sc.G) (h_loc_8730 : M ≤ sc.T ^ (1 / 1000 : ℝ)) (h_loc_11725 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_889
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  obtain ⟨h_arg_1689, -⟩ := combined_scale_error_le (M := M) (e := 0) h_le_889 lift_compatibility_1 hle_120 h_loc_11725 le_rfl (by positivity)
  have h_loc_451 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_4037 : M * (1 / sc.T) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right h_loc_8730 (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add adj_101 _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [h_le_4037, h_arg_1689, h_loc_451]

set_option maxHeartbeats 800000 in
theorem exists_stabilizer_scale_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ} {RationalGradedStabilizer Q q₁ measure_index_size : ℕ} [NeZero RationalGradedStabilizer] [NeZero Q] [NeZero q₁]
    [NeZero measure_index_size] {R₀ : ℕ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    Real.log RationalGradedStabilizer ≤ US → Real.log q₁ ≤ US → scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η),
    ∀ ζ : ∀ x : AdmissibleScale Φ β r, ResidueCellEstimate w sc q₁ ((root_certificate_of_scale_1 (β := β) h η k₀ x).concatenate_intervals h η), (∀ x, prime_power_residue_family_condition.ResidueMomentBounds (ζ x)) →
    ∀ i : Fin 3,
      wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) Q (Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100))
              (R₀ / (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ)) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) ∧
        wit_102 (change_box_modulus (β := β) (some (projective_residue_finset i)) measure_index_size (Inv_100.wei_100 fun x => (ζ x).toInv_100))
          (R₀ / (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ)) (4 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc RationalGradedStabilizer Q q₁ measure_index_size _ _ _ _ R₀ hN hR h_loc_10252 hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have h_lt_505 : 0 < scale_threshold β r := by
    have := hN.one_le_rank
    unfold scale_threshold
    omega
  set t : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) with h_arg_6956
  obtain ⟨h_le_889, h_le_4642, h_loc_2794, lift_compatibility_1⟩ := inverse_power_scale_bounds hE.exists_small_power_specialization.1 hE.cubic_splitting_bound hE.bound_eq_trans
  obtain ⟨hu0, h_loc_2716, h_loc_1774, h_ne_zero_489⟩ := small_power_scale_bounds hE.exists_small_power_specialization.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_889
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have hle_120 := sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans hle_120
  have hne_106 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos continuous_matrix_eq
  have h_le_4717 : sc.T ≤ sc.G ^ 2 := hle_120.trans (le_self_pow₀ continuous_matrix_eq (by norm_num))
  set M : ℝ := (Fintype.card (AdmissibleScale Φ β r) : ℝ) with h_arg_5284
  have h_loc_8730 : M ≤ u := hE.step_bound
  have h_loc_11725 : M ≤ sc.T := h_loc_8730.trans h_loc_1774
  have h_le_7479 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_le_4631 : Real.log RationalGradedStabilizer ≤ u := h_loc_10252.trans hR.small_scale_le
  have h_loc_5093 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_le_7479).trans (mul_le_mul_of_nonneg_right h_loc_8730 hu0)
  have h_le_6478 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul h_loc_1774 h_loc_1774 hu0 adj_101.le
  have height_bound_prod : ∀ n : ℕ, Real.log (∏ _α : AdmissibleScale Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.beta_condition
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_loc_12609 : (r : ℝ) ≤ coordinates_of_weight_operator β r := by
    have h1 : 60 * (r : ℝ) / β ≤ coordinates_of_weight_operator β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.one_div_beta_le
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_le_one_twentieth]
    linarith only [h1, h2]
  have theta_pow_le_scale_1 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_le_6772]) (by norm_num)) hE.power_le_tensor_height
  have h_le_7878 : (scale_threshold β r : ℝ) = coordinates_of_weight_operator β r + 2 * r := by simp [scale_threshold]
  have h_le_2761 : (coordinates_of_weight_operator β r : ℝ) + 2 * r ≤ sc.T := by
    have h_loc_1937 : (coordinates_of_weight_operator β r : ℝ) ≤ Θ := hR.weight_coordinate_le_theta
    have h3 := mul_le_mul_of_nonneg_right h_le_6772 (by linarith only [h_le_6772] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_loc_1937, h3, e, theta_pow_le_scale_1, h_loc_12609, h_le_6772]
  have h_le_5827 : (1 : ℝ) ≤ scale_threshold β r := by rw [h_le_7878]; linarith only [h_loc_12609, hr1]
  have h_le_1071 : (scale_threshold β r : ℝ) ≤ sc.T := by rw [h_le_7878]; exact h_le_2761
  have h_loc_21011 : 0 < scale_by_seven_fifths h * scale_threshold β r := by
    unfold scale_by_seven_fifths; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_arg_6956]; exact Real.toNNReal_pos.mpr h_loc_21011
  have h_le_6537 : (t : ℝ) = scale_by_seven_fifths h * scale_threshold β r := Real.coe_toNNReal _ h_loc_21011.le
  have h_loc_10537 : sc.T ≤ (t : ℝ) := by
    rw [h_le_6537]
    refine h_loc_2794.trans ?_
    unfold scale_by_seven_fifths
    have := hN.h_pos
    nlinarith only [h_le_5827, this]
  have h_loc_451 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_7742 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [h_le_6537]; exact h_loc_21011), h_le_6537]
    have e : sc.G ^ 2 * (scale_by_seven_fifths h * scale_threshold β r) = scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := (one_div_le_one_div_of_le adj_101 h_loc_10537).trans h_loc_451
  have h_le_7296 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith only)
  have h_loc_9634 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have h_loc_10339 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [h_loc_9634]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hle_120 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_le_7296]
  have h_lt_325 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [h_loc_9634]
    exact one_le_mul_of_one_le_of_one_le pol_110 (one_le_pow₀ continuous_matrix_eq)
  obtain ⟨h_arg_2503, h_arg_8113, h_arg_14244, h_arg_7137, h_arg_8177⟩ := quadratic_growth_bounds_1 (T := sc.T) (G := sc.G) (M := M) (ρ := (scale_threshold β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_le_889 lift_compatibility_1 hle_120 h_le_7479 h_loc_11725 h_le_5827 h_le_1071 h_lt_325 h_loc_10339
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_ne_90, h_arg_4214⟩ := log_scale_constant_nonneg (T := sc.T) (G := sc.G) (M := M) (ρ := (scale_threshold β r : ℝ))
    h_le_889 lift_compatibility_1 hle_120 h_le_7479 h_loc_11725 h_le_5827 h_le_1071 hK
  have intertwine_transformed_operator : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.linear_count_le_log_cube.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num)))
  obtain ⟨h_arg_1689, h_arg_1355⟩ := combined_scale_error_le (M := M) h_le_889 lift_compatibility_1 hle_120 h_loc_11725 sc.ramification_index_pos.le intertwine_transformed_operator
  have hr : FiniteIndexData.SeparatedScaleBounds (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ continuous_matrix_eq (show 20 ≠ 0 by norm_num), h_le_889, hle_120]
    · linarith only [le_self_pow₀ continuous_matrix_eq (show 2 ≠ 0 by norm_num), h_le_889, hle_120]
    · exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ continuous_matrix_eq
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hE.power_bound
  have hpi := finite_family_scale_bound (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ continuous_matrix_eq (show 3 ≠ 0 by norm_num), h_le_889, hle_120])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hE.power_bound) hK0 h_arg_8113 h_ne_90 le_rfl
  have h_loc_5264 := residue_moment_scale_estimate (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ continuous_matrix_eq (show 3 ≠ 0 by norm_num), h_le_889, hle_120])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) hE.power_bound) hK0 h_arg_8113 h_ne_90 le_rfl
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  have h_loc_20259 := combined_scale_error_bound_2 h_le_889 lift_compatibility_1 hle_120 h_loc_8730 h_loc_11725
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (RationalGradedStabilizer : ℝ)) ≤ sc.T ^ 2 := by
      rw [height_bound_prod]; exact (h_loc_5093 h_le_4631).trans h_le_6478
    have hl := ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure.place_parameter_estimate hr (some (projective_residue_finset i)) Q (Y := Inv_100.wei_100 fun x => (J x).toEquivariantApproximation.toInv_100)
      (σ := sc.T) hN.one_le_rank pol_110 h_le_4717 hH (h_le_1071.trans h_le_4717) h_arg_2503 h_arg_14244 h_arg_4214 hpi
    exact witt_complexity_bound_mono_1 (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image hl) (fun _ => rfl) (h_arg_7137.trans h_loc_7742)
      (by linarith only [h_arg_1689, h_loc_451, h_le_2983])
  · have hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [height_bound_prod]; exact (h_loc_5093 (hl₁.trans hR.small_scale_le)).trans h_le_6478
    have hl := ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure.place_parameter_estimate hr (some (projective_residue_finset i)) measure_index_size (Y := Inv_100.wei_100 fun x => (ζ x).toInv_100)
      (σ := sc.T) hN.one_le_rank pol_110 h_le_4717 hH (h_le_1071.trans h_le_4717) h_arg_2503 h_arg_14244 h_arg_4214 h_loc_5264
    exact witt_complexity_bound_mono_1 (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.witt_bound_of_cartier_image hl) (fun _ => rfl) (h_arg_7137.trans h_loc_7742) h_loc_20259

end ExtendedRiemannHypothesis_1.FiniteSetMeasure_5
