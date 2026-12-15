module

public import P.IntervalIndexUnique_M63071
public import P.PowLeRpowInvOfMulLe_M05345
public import P.PrimePowerWeightEstimate_M66666
public import P.ExistsNonnegativeFamilyPair_M21336
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M56625
public import P.GridIntervalScaleBound_M01560
public import P.FiniteBallConditionEstimate_M17403
public import P.IterateBallRowBound_M99832
public import P.ScaledErrorLeSqError_M58953

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem prime_power_scale_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {κ m k d Q q' i₀ kl linear_approximation_filter : ℕ} [NeZero Q]
    [NeZero q'] (entry_bound_and_exists_pullback : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + linear_approximation_filter ≤ g.K) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_loc_2028 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_le_313 : finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q) (hsq : finite_ball_condition w sc g i₀ kl linear_approximation_filter m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (iterate_ball_bound g i₀ kl linear_approximation_filter m d α.2))
    (ζ₂ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc q' (normalized_ball_weight g i₀ kl linear_approximation_filter β))
    (ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) α.2))
    (h₁ : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α)) (h₂ : ∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ₂ β)) (h : ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) :
    FiniteIndexData.SquareCornerBounds (normalized_coordinate_family (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100))
        (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ₂ β).toInv_100))))
      (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
      (5 * m * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have global_bound_of_local_estimates_1 : k ≤ m := by omega
  obtain ⟨h_le_5226, ha, hb⟩ := FiniteMeasureSum.modular_error_identity entry_bound_and_exists_pullback
  obtain ⟨h_loc_19625, h_loc_6344, he0⟩ := FiniteMeasureSum.scaled_error_le_sq_error hT
  have key := FiniteMeasureSum.invariant_family_modulus_transfer (w := w) (Q := Q) (q' := q') global_bound_of_local_estimates_1 (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (modular_error m k) (1 - modular_error m k) ha hb
    (F := fun α => (ζ₁ α).toInv_100) (H := fun α => (ζ α).toInv_100) (G := fun β => (ζ₂ β).toInv_100)
    (e := fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' h_loc_11117
    have height_bihomogeneous_le : ((FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, det_eq_weight_two_minor, hle, hbase, bounded_field_representation_one⟩ := iterate_ball_row_bounds (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) entry_bound_and_exists_pullback height_bihomogeneous_le
    obtain ⟨h_arg_2917, h_loc_4139, h_loc_9423, h_mem_1748⟩ := FiniteMeasureSum.iterate_ball_row_bound (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter)
      (n := sc.n) hK hmn entry_bound_and_exists_pullback height_bihomogeneous_le
    obtain ⟨h_arg_7412, htS, h_arg_13976⟩ := ball_row_profile_dichotomy (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) hK (n := sc.n) (k := k)
      (row := (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2) (by omega)
    obtain ⟨h_loc_8606, h_le_2318, h_arg_11442⟩ := ball_row_profile_dichotomy (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) hK (n := sc.n) (k := m)
      (row := (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2) hmn
    obtain ⟨-, -, h_loc_14013⟩ := row_error_le_profile (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) hK hmn d (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2
    have htop : ∀ j μ, row_weight m k (iterate_ball_bound g i₀ kl linear_approximation_filter m d) (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 j μ +
        (1 - modular_error m k) * row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 j μ ≤
        ball_row_profile g i₀ kl linear_approximation_filter m (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 j μ := fun j μ => by
      have h := h_loc_14013 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have h_loc_276 : ∀ j μ, row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 j μ = 0 ∨
        row_profile (iterate_ball_bound g i₀ kl linear_approximation_filter m d) (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 j μ = 1 := fun j μ => by
      unfold row_profile
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = iterate_ball_bound g i₀ kl linear_approximation_filter m d (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 →
        a₀ = iterate_ball_bound g i₀ kl linear_approximation_filter m (d + 1) (FiniteMeasureSum.up global_bound_of_local_estimates_1 β).2 →
        ∀ (z₁ : ResidueCellEstimate w sc Q a₁) (z : ResidueCellEstimate w sc Q a₀), prime_power_residue_family_condition.ResidueMomentBounds z₁ → prime_power_residue_family_condition.ResidueMomentBounds z →
        dist (filtration_level_condition_bounded_filtration_map Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - modular_error m k) • (ζ₂ β).Y X') ⊞₂
          modular_error m k • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) (z.Y Z) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [det_eq_weight_two_minor] at h0
      subst h1 h0
      exact SignedPairingIdentities.ModularMeasure_6.exists_nonnegative_family_pair h_le_5226 hT h_loc_2028 ⟨h_arg_2917, h_arg_7412, h_loc_4139, h_loc_8606⟩ ⟨h_loc_9423, htS, h_mem_1748, h_le_2318⟩ h_arg_13976 h_loc_276
        h_arg_11442 hle hbase bounded_field_representation_one htop (FiniteMeasureSum.finite_ball_condition_estimate hmn hK h_le_313 hsq _) hq hQ hz₁ (h₂ β) hz h_loc_11117
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) h_loc_19625
  · intro α hα X hX
    exact le_trans (FiniteMeasureSum.grid_interval_scale_bound hT h_loc_2028 hmn hK h_le_313 hQ d α.2 rfl
      (iterate_ball_bound_eq (g := g) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) entry_bound_and_exists_pullback hα) (ζ₁ α) (ζ α) X hX) h_loc_6344

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
