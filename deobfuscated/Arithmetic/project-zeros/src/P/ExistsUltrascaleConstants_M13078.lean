module

public import P.UltrascaleParameterBounds_M71440
public import P.UltrascalePowerBounds_M06661
public import P.NumberFieldApproximationData_M04769
public import P.AdjointInvariantProjector_M93831
public import P.NegMulErrorBound_M48366
public import P.WeightConcatenateIntervals_M49644
public import P.RootWeightBounds_M47732
public import P.ExistsRefinedAffineRelation_M76418
public import P.ScaleLogEstimate_M43346
public import P.LargeScaleLogEstimate_M67974
public import P.AffineMulLeOfBounds_M25532

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem exists_ultrascale_constants : ∀ c₀ : ℕ, ∃ h_arg_3977 : ℕ, ∀ is_admissible_complex_vector : ℝ, 0 < is_admissible_complex_vector → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → NumberFieldApproximationData η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ is_admissible_complex_vector * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧ 2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧ (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, family_mass sc.n ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, family_mass sc.n ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))) η m 0 (integer_scale η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun is_admissible_complex_vector hKc => ⟨70 + 2 * Real.sqrt is_admissible_complex_vector, by linarith [Real.sqrt_nonneg is_admissible_complex_vector], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt is_admissible_complex_vector⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn analytic_condition_12 extension_size_le hmn h_mem_156 hgm h_loc_7959 h_le_3069 h_loc_17465 h_arg_13508
    h_le_8100 h_ne_zero_955 hD h_loc_9999 hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow
  subst hsn
  have h_loc_14917 : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have h_le_8713 : 1000 * Real.sqrt is_admissible_complex_vector ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := analytic_condition_12.ge
  have theta_pow_le_scale_1 := analytic_condition_12.pow_le
  have hlt_103 := analytic_condition_12.coeff_gap_sub_one
  have h_loc_22210 : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans theta_pow_le_scale_1
  have pol_110 : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans h_loc_22210
  have adj_101 : 0 < sc.T := by linarith
  have hh := hSE.scale_pow_le_2
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans hh
  have h_le_2366 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log adj_101 ?_) analytic_condition_12.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.scale_error_le_fourth_pow
    have := analytic_condition_12.measure_eq_of_bound
    omega
  have h_loc_6446 : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.hundred_le_thirtieth_power (by positivity)
  have h_le_4595 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.scale_error_le_fourth_pow
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have h_le_5238 : 1 ≤ side := by
    by_contra hs
    have h_loc_8439 : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [h_loc_8439, Real.zero_rpow (by norm_num)] at h_ne_zero_955
    linarith
  have coordinate_height_bound_one : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast h_le_5238)
  have h_loc_8439 : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans coordinate_height_bound_one
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans h_le_3069
  set S : ℝ := ∑ i : σ₀, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))) η m 0 (integer_scale η) with h_loc_17124
  have hwt : ∀ i : σ₀, 0 ≤ RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))) η m 0 (integer_scale η) ∧
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))) η m 0 (integer_scale η) ≤ m := fun i =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.root_weight_bounds hlt_103 (analytic_condition_12.error_le_inv_two_pow.trans (by norm_num)) fun j k => by
      simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have h_loc_13532 : ∑ i : σ₀, family_mass sc.n ((RootEnumerationCertificate.exists_refined_invariant_approximation (g (Sum.inr i))).concatenate_intervals h η) = h * S := by
    rw [h_loc_17124, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.weight_concatenate_intervals (by linarith) hlt_103 hmn
      (exists_refined_affine_relation hlt_103 (hgm _) (h_mem_156 _))
  have level_ne_one : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have exc_100 : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_loc_12444 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_loc_9228 : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have h_loc_6584 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_6291 : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [level_ne_one, exc_100, h_loc_12444, ← Finset.sum_mul, h_loc_13532, h_loc_9228, h_loc_6584, h_loc_6291]
  simp only [prime_power_residue_family_condition.neg_mul_error_bound]
  have modular_divisibility := RealLogarithm_4.scale_log_estimate (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) h_loc_14917 h_loc_22210 hΘ theta_pow_le_scale_1 hh hN1 h_loc_17465
    analytic_condition_12.names h_le_2366 h_arg_13508 h_le_4595 hD h_loc_9999 hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation
  have PB := RealLogarithm_4.large_scale_log_estimate (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt is_admissible_complex_vector)
    h_loc_14917 hc₀ h_loc_22210 hΘ theta_pow_le_scale_1 hh hN1 h_loc_17465 hM1 analytic_condition_12.names coordinate_height_bound_one h_arg_13508 h_le_4595 extension_size_le hD h_loc_9999 hε0 congruent_one_pow hS0 hSM
    (by linarith [Real.sqrt_nonneg is_admissible_complex_vector])
  have joint_weight_filtration := RealLogarithm_4.large_scale_dimension_estimate (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt is_admissible_complex_vector) h_loc_14917 h_loc_22210 hΘ theta_pow_le_scale_1 hN1 analytic_condition_12.names hM₁ hKc h_loc_7959 h_le_2366 hε0 hδ
    (by linarith [Real.sqrt_nonneg is_admissible_complex_vector]) (by linarith [Real.sqrt_nonneg is_admissible_complex_vector]) h_le_8713
  exact ⟨modular_divisibility.1, modular_divisibility.2.1, modular_divisibility.2.2.1, modular_divisibility.2.2.2.1, PB.1, PB.2, joint_weight_filtration.1, modular_divisibility.2.2.2.2.1, joint_weight_filtration.2.1, joint_weight_filtration.2.2,
    modular_divisibility.2.2.2.2.2.1, h_loc_8439, modular_divisibility.2.2.2.2.2.2⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies
