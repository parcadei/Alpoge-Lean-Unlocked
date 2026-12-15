module

public import P.EventualEstimateOfGaloisMeasure_M45467
public import P.ExistsUniformResidueFamilyBound_M52898
public import P.CardConfigurationSumLe_M00712
public import P.ResidueConditionMono_M52460
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_finite_family_bound (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → NumberFieldApproximationData η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (UniformModulusBoxApproximation w sc h η (indexed_configuration m r Λ × Fin N) (fun α => induced_integer_profile f α.1) (2 ^ side)
      (h * (∑ α : indexed_configuration m r Λ × Fin N, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1)) η m 0 (integer_scale η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) := by
  obtain ⟨h_arg_1804, hA⟩ := FiniteResidueWeights.eventual_estimate_of_galois_measure hH
  obtain ⟨h_arg_10854, hB⟩ := FiniteResidueWeights.exists_uniform_residue_family_bound hH
  refine ⟨max h_arg_1804 h_arg_10854, fun cp hcp => ?_⟩
  obtain ⟨finite_size_condition_1, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨finite_size_condition_1 + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨isa_101, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨coordinate_transform, submodule_independence⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max isa_101 coordinate_transform) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_loc_24702 hn analytic_condition_12 uniform_point_valuation_bound h_lt_392 hrm hmn h_loc_17340 hfm hN1 hN2
    he0 h_le_8100 hY hη hE h_loc_9999 hρ hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow h_lt_879
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [analytic_condition_12.ge]
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) analytic_condition_12.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) h_loc_24702.scale_pow_le_2
  have h_loc_1546 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_5806) hN1
  have h_loc_20506 : (0 : ℝ) ≤ N := by linarith
  have lie_103 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (indexed_configuration m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have h_loc_12597 : UltrascaleParameterBounds (max (max isa_101 coordinate_transform) 1) Θ sc h η (Fintype.card (indexed_configuration m r Λ ⊕ FiniteResidueWeights.witt_coordinate_bound_3 m r Λ)) :=
    { analytic_condition_12 with names := le_trans (by exact_mod_cast FiniteResidueWeights.card_configuration_sum_le m r Λ) analytic_condition_12.names }
  have h_loc_14943 : NumberFieldApproximationData η (FiniteResidueWeights.extend_configuration_weights (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine h_loc_17340 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine h_loc_17340 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have h_linIndep_45 : ∀ α k, FiniteResidueWeights.extend_configuration_weights (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max isa_101 coordinate_transform) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    h_loc_24702 hn analytic_condition_12 uniform_point_valuation_bound hrm hmn h_loc_17340 hfm hN1 hN2 he0 h_le_8100 hY hη hE h_loc_9999 hρ hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow h_lt_879
  have hlo_162 : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (FiniteResidueWeights.weighted_count_nonneg_1 f _ hh analytic_condition_12.coeff_gap_sub_one hE) (div_nonneg hh h_loc_20506)
  have h_loc_3351 : (N : ℝ) * (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) analytic_condition_12.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [analytic_condition_12.ge]) hh
    rw [mul_add, hlo_162]
    linarith
  obtain ⟨K⟩ := submodule_independence (max (max isa_101 coordinate_transform) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (indexed_configuration m r Λ) (FiniteResidueWeights.witt_coordinate_bound_3 m r Λ)
    (FiniteResidueWeights.extend_configuration_weights (m := m) (r := r) f) side N (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    h_loc_24702 hn h_loc_12597 uniform_point_valuation_bound hmn h_loc_14943 h_linIndep_45 (FiniteResidueWeights.configuration_card_bound hcp Λ h_lt_392 hrm) hN1 hN2 h_le_8100 hY hη hD0 h_loc_3351
    hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow s hs
  have h_loc_10212 : (∑ α : indexed_configuration m r Λ × Fin N, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1)) η m 0 (integer_scale η)) =
      N * ∑ α : indexed_configuration m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α)) η m 0 (integer_scale η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := FiniteResidueWeights.weighted_count_single_exception (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have h_le_1908 : (Fintype.card (indexed_configuration m r Λ ⊕ FiniteResidueWeights.witt_coordinate_bound_3 m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast FiniteResidueWeights.card_configuration_sum_le m r Λ
  have h_loc_24386 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h_loc_13328 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h_loc_1546) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh h_loc_13328
  have f2 : (finite_size_condition_1 * h) * (Fintype.card (indexed_configuration m r Λ ⊕ FiniteResidueWeights.witt_coordinate_bound_3 m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (finite_size_condition_1 * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg h_loc_20506 (by linarith))
    exact mul_le_mul_of_nonneg_left h_le_1908 (mul_nonneg (by linarith) hh)
  have map_ring_bifiltration_exp_mul_exp : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) h_loc_20506) hE
  have lie_bracket_matrix_intertwine : 0 ≤ finite_size_condition_1 * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) map_ring_bifiltration_exp_mul_exp
  have bracket_eq_zero_of_fixed : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : FiniteResidueWeights.witt_coordinate_bound_3 m r Λ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (FiniteResidueWeights.extend_configuration_weights (m := m) (r := r) f (Sum.inr i))) η m 0 (integer_scale η)) *
          (side * Real.log 2) +
        finite_size_condition_1 * h * Fintype.card (indexed_configuration m r Λ ⊕ FiniteResidueWeights.witt_coordinate_bound_3 m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : indexed_configuration m r Λ × Fin N, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1)) η m 0 (integer_scale η)) *
          (side * Real.log 2) +
        (finite_size_condition_1 + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [h_loc_10212, hsplit]
    linarith [f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, hlo_162]
  have hR : Θ ^ finite_size_condition_1 * N ≤ Θ ^ (finite_size_condition_1 + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_le_5806 (by linarith)) h_loc_20506
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_13642 : (coordinate_transform : ℝ) ≤ ((max (max isa_101 coordinate_transform) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right isa_101 coordinate_transform) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max isa_101 coordinate_transform) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - coordinate_transform * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_loc_13642 h_loc_3903
    linarith
  obtain ⟨st', hy⟩ := RationalBoxApproximation.mono hD hR le_rfl (by linarith : finite_size_condition_1 * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ (finite_size_condition_1 + 2) * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.residue_condition_mono hU' (by linarith : finite_size_condition_1 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ (finite_size_condition_1 + 2) * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) K.abv

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
