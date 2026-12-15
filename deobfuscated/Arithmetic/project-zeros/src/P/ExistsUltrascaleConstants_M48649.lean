module

public import P.CubicSplittingHeightData_M91463
public import P.SqrtSumConstMulSqrtSq_M69331
public import P.AdjointInvariantProjector_M93831
public import P.NegMulErrorBound_M48366
public import P.ScaleSqrtCardBounds_M24545
public import P.CardSumSelfMul_M44996
public import P.WeightConcatenateIntervals_M49644
public import P.RootWeightBounds_M47732
public import P.RescaledIntervalsEqMin_M75229
public import P.FamilyBoundComponent_M59124

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

set_option maxHeartbeats 800000 in
theorem exists_ultrascale_constants : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (h_arg_3977 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → RootEnumerationCertificate) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ h_loc_18639 ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → h_loc_18639 = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ h_loc_18639 ∧ h_loc_18639 ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, family_mass sc.n (double_root_weight h η a (Sum.inr i)) *
          (Real.log (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ WeightedIrreducibilityBounds ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, family_mass sc.n (double_root_weight h η a (Sum.inr i)) *
          (Real.log (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, RootEnumerationCertificate.wt (rescale_root_certificate (a α) (1 / 2)) η m 0 (integer_scale η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      h_loc_18639 + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * h_arg_11968 + 2 * (2 * Θ) ^ 10 ≤ C * N' * (h_arg_11968 + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em hH q' hq' R₀ D₀ h_loc_18639 ε
    hR₀ h_loc_8654 h_loc_21922 hε
  subst hR₀ h_loc_8654 h_loc_21922 hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have h_loc_16539 : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_4032 : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have nor_101 : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have h_loc_19580 : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 h_le_4032).trans hS.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by norm_num)) h_loc_19580
  have h_loc_3391 : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h_le_5806 (by norm_num)) h_loc_19580
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ h_le_5806) hH.eight_le_level
  have hP :=
    RealMeasureBounds.scale_sqrt_card_bounds h_loc_22210 h_loc_7234 h_loc_19580 hN1 hH.period_index_le_exp hH.offset_nonneg hH.valuation_le_one_of_integral_model
  clear h_loc_19580 h_le_4032
  have hme_102 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ pol_110 (by omega : 8 ≤ c)).trans hH.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hme_102
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_2736 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have h_le_4130 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_7722
  have h_loc_4601 : Real.log sc.T ≤ Θ := (Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_3732)).trans h_le_2736
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_6777 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.rational_ultrascale_bounds.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.log_growth_bound_1]
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have val_151 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_loc_9783 : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have lie_103 : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.nat_abs_le_level_bound
  have h_le_6669 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.measure_eq_1
  have he0 := hH.nonneg_of_box_bound
  have he1 := hH.linear_count_le_log_cube
  have h_le_1001 := hH.offset_nonneg
  have h_le_7155 : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have h_loc_13112 : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have h_loc_1843 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt lie_103
    have h2 := mul_le_mul_of_nonneg_left h_loc_13112 h_le_7155
    linarith
  have h_le_2888 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left h_le_3767 h_le_5806
  have h_le_7863 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have h_le_4165 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h_le_4541 : 0 ≤ 1 / sc.T := by positivity
  have h_le_4464 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_lt_589 : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left h_le_1001 h_loc_13112
  have h_le_1058 : o ≤ 1 := by linarith [hP.2.2.1]
  have h_le_5543 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) h_loc_9783 matrix_comparison_of_local_data (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have h_le_7521 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) val_151)
    rwa [Real.sqrt_one] at this
  have hlo_118 : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) h_loc_4601 h_ne_zero_849
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have h_loc_15676 : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := FiniteFamily.sqrt_sum_card_mul_le (σ := σ) (N := N') h_loc_9783 h_le_5806
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h_loc_4601 h_ne_zero_849
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg h_le_3767 h_le_7155)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have h_le_8210 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_5806 (by norm_num)) h_le_7155
  have h_loc_7074 : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg h_le_3767 13) h_le_7155]
  have h_ne_zero_368 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_loc_15887 : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.secondary_pow_mul_le_main
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have h_le_5342 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_loc_15887 (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have h_loc_14689 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h_le_2579 : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul h_loc_1916 (pow_le_pow_left₀ h_ne_zero_368 h_le_6669 2) (sq_nonneg _) h_le_3767
  have h_loc_2746 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ adj_101]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast nor_101) h_le_4130).trans hH.log_growth_le
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) form_nonneg_of_mem
    linarith
  have h_ne_zero_861 : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have h_le_7144 : η ≤ 1 / 10 ^ 4 := by
    have := hS.error_le_inv_two_pow
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) ∧
      RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) ≤ m := fun i =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.root_weight_bounds hS.coeff_gap_sub_one h_le_7144 fun j k => (min_le_left _ _).trans ((hH.box_parametrization_affine_relations i).2.1 j k)
  have h_le_5023 : m ≤ sc.n := by exact_mod_cast hmn
  have h_loc_13532 : ∀ i, family_mass sc.n (double_root_weight h η a (Sum.inr i)) =
      h * RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) := fun i =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.weight_concatenate_intervals log_height_linear_family hS.coeff_gap_sub_one h_le_5023 (ResidueWeights_2.FiniteWeightedSums.rescale_affine_relations_1 (hH.box_parametrization_affine_relations i) (1 / 2))
  have hlq : ∀ i, Real.log (sum_coordinate_bounds σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_loc_5769 : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA h_ne_zero_861 form_nonneg_of_mem
    have a3 := mul_le_mul_of_nonneg_left a2 log_height_linear_family.le
    linarith
  have h_loc_2605 : h * (∑ α, RootEnumerationCertificate.wt (rescale_root_certificate (a α) (1 / 2)) η m 0 (integer_scale η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * RootEnumerationCertificate.wt (rescale_root_certificate (a i) (1 / 2)) η m 0 (integer_scale η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have h_loc_7940 := mul_le_mul_of_nonneg_left h_loc_2605 lie_103
  have h_ne_zero_699 : 0 ≤ N' * (h * (∑ α, RootEnumerationCertificate.wt (rescale_root_certificate (a α) (1 / 2)) η m 0 (integer_scale η)) * (eq * Real.log 2)) :=
    mul_nonneg lie_103 (mul_nonneg (mul_nonneg log_height_linear_family.le (Finset.sum_nonneg fun i _ => (hW i).1)) h_ne_zero_368)
  obtain ⟨h_le_889, h_arg_12789, h_arg_612, h_arg_1141⟩ := FiniteFamily.scale_power_bounds_4 h_loc_22210 theta_pow_le_scale_1 hme_102
  have h_le_8148 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_le_2736 (pow_nonneg adj_101.le 5)
    linarith
  have h_le_518 : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_le_2736 (pow_nonneg adj_101.le 6)
    linarith
  have h_le_6628 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ h_loc_7722)
  have h_loc_17315 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) h_loc_22210 9
    norm_num at this
    linarith
  have h_le_4078 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_loc_17315 (by positivity)
  have h_loc_9999 := hH.log_cost_le_time_sq
  have hD0 := hH.degree_nonneg_of_rank_zero
  have h_loc_21313 : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right h_loc_9783 lie_103
  have h_le_1749 : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le val_151 hN1
  have h_loc_20464 := mul_le_mul_of_nonneg_right hP.2.1 log_height_linear_family.le
  have h_loc_13953 : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul h_loc_9783 (pow_le_pow_left₀ form_nonneg_of_mem h_loc_1916 2) (sq_nonneg _) h_le_3767
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h_le_5806 (by norm_num)
    linarith
  have h_loc_9465 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left h_loc_13953 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) lie_103) log_height_linear_family.le)
    linarith
  have h_le_5955 : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) log_height_linear_family.le
  have h_le_2204 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 h_le_2579 (mul_nonneg form_nonneg_of_mem (sq_nonneg _)) (by norm_num)
    have abv_100 : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul h_loc_7234 (pow_le_pow_left₀ (by norm_num) h_loc_7234 2) (by norm_num) h_le_3767
      norm_num at this
      linarith
    linarith
  have h_loc_3955 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left h_le_2204 h_le_5955
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_21313 (by norm_num)) log_height_linear_family.le)
        (by positivity)
    linarith
  have h_le_4347 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have h_loc_4593 := mul_le_mul_of_nonneg_left h_le_4347 h_le_5955
  have h_le_1543 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ pol_110 (by norm_num)).trans hme_102
  have h_le_4478 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ pol_110 (by norm_num)
  have map_zeta_ratio_inv_action : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg log_height_linear_family.le matrix_comparison_of_local_data) lie_103) (sq_nonneg _)
  have determinant_product_equations_of_fintype : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg log_height_linear_family.le matrix_comparison_of_local_data) lie_103) (mul_nonneg (mul_nonneg he0 form_nonneg_of_mem) (sq_nonneg _))
  have unit_equation_ratio_height_le : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right log_height_linear_family.le h_le_1749
  have h_loc_21661 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right h_loc_16539 (mul_nonneg (mul_nonneg (mul_nonneg log_height_linear_family.le matrix_comparison_of_local_data) lie_103)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 form_nonneg_of_mem) (sq_nonneg _))) zero_le_one))
  have h_le_4948 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le h_le_5806 (le_trans (by norm_num) h_loc_16539 : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have h_le_8768 : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg h_le_3767 _
  have h_le_1350 : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h_loc_7234 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.le_iff_of_bounded_relation]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_le_5806
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left lie_103 (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.one_le_radius]) hH.le_iff_of_bounded_relation 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    linarith [hH.eight_le_level]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h_loc_13112 (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 h_le_6777 zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, hlo_118, h_le_8210, mul_nonneg (pow_nonneg h_le_3767 13) h_le_7155]
  · have := mul_nonneg lie_103 hD0
    have := mul_nonneg (pow_nonneg adj_101.le 5) h_le_6628
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg h_le_7155 h_le_1001) h_le_4541
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ adj_101]
      linarith
    linarith
  · linarith [hP.1, h_loc_7074]
  · exact h_loc_7722
  · simp only [h_loc_13532, hlq, h_loc_5769]
    rw [FiniteFamily.card_sum_self_mul]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.scale_eq_small_power]
    have h1 := mul_le_mul h_loc_9783 h_le_6669 h_ne_zero_368 h_le_3767
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact FiniteFamily.sqrt_sum_error_le adj_101 he0
  · simp only [h_loc_13532, hlq, h_loc_5769]
    rw [FiniteFamily.card_sum_self_mul]
    linarith
  · have ist_101 : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left h_loc_1843 (pow_nonneg h_le_3767 13)
    have ite_101 : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right h_le_1350 (mul_nonneg (pow_nonneg h_le_3767 13) lie_103)
    have ite_102 : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_5806 (by norm_num)) lie_103
    have fou_104 : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right h_le_4948 lie_103
    have iterate_five_apply : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans h_loc_7234 (le_self_pow₀ h_le_5806 (by norm_num))) (le_mul_of_one_le_right (pow_nonneg h_le_3767 _) hN1)
    have iterate_six_apply : 1 / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      exact pol_110
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [hlo_101]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (h_le_7863.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left h_le_7863 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact FiniteFamily.finite_sum_sqrt_bound adj_101 key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 h_le_7863 h_le_4165 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h_le_7863 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := FiniteFamily.finite_sum_sqrt_bound (σ := σ) (N := N') adj_101 key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have abv_100 : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_loc_7234 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right abv_100 (pow_nonneg h_le_3767 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left h_le_8768 h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg lie_103 hH.parameter_nonneg_1)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg lie_103 hH.error_nonneg_1)
    linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
