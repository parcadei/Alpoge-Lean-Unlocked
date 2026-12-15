module

public import P.ExistsIntegralAdjointSeparator_M34069
public import P.NumberFieldApproximationData_M04769
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.ResidueMeasureOfGalois_M86618
public import P.ArithmeticCondition_M41197
public import P.ScaledLogLeLogPower_M27173
public import P.LogarithmicScaleBounds_M35918
public import P.ExistsFiniteFamilyExponent_M68822
public import P.OneLeUltrascaleHeight_M07607

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_scale_constants (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) (hF : ExtendedRiemannHypothesis_1.Filter.arithmetic_condition_1) :
    ∃ (h_arg_3977 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → NumberFieldApproximationData η f → integer_family_growth_condition cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h E ρ o ε U δ : ℝ), FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : RootScaleBounds w sc h η β ⌊cp * m / 2⌋₊ (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (root_enumeration_of_index f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * indexed_family_weight η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : finite_family_index m ⌊cp * m / 2⌋₊ Λ N₁, ResidueCellEstimate w sc (2 ^ eq) ((root_enumeration_of_index f α).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds S.y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨h_arg_8928, hW⟩ := LogarithmicWeights.exists_finite_family_exponent hH hT
  refine ⟨h_arg_8928, 2, fun ce hce β cp hβ h_le_1699 hcp => ?_⟩
  obtain ⟨prime_level_bound, h_loc_18551, hW⟩ := hW ce hce cp hcp
  obtain ⟨ChainMatrixConditions, hCf, hN⟩ := LogarithmicWeights.exists_eventual_power_window prime_level_bound h_loc_18551 cp hcp
  refine ⟨ChainMatrixConditions, hCf, fun ϑ A₁ theta_pos_1 hA₁ => ?_⟩
  obtain ⟨bounded_projection_weight, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ theta_pos_1 hA₁ bounded_projection_weight a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η h_le_3447 h_loc_13417 n hn1 hn2 m hm1 par_101 Λ _ _ _ f e₀ side hΛ h_loc_17340 h_arg_224 hfm hs1 det_eq_weight_two_minor he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, h_arg_10458, h_arg_14000, h_arg_2544, h_arg_11184, hN1, h_le_3333, h_arg_1403, h_le_5001, h_arg_5571, h_arg_8970, hN⟩ :=
    hN x hx η h_le_3447 h_loc_13417 n hn1 hn2 m hm1 par_101 (Fintype.card Λ) Fintype.card_pos hΛ side hs1 det_eq_weight_two_minor
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, h_le_3333, h_arg_1403, h_le_5001, h_arg_5571, h_arg_8970, ?_⟩
  intro w sc h E ρ o ε U δ hS hn h_loc_1940 hE hρ dedekind_valuation double_le_scaled_pow h_le_1001 ho hε0 hε prime_bound_le _ h_lt_879
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.hundred_le_thirtieth_power hS.scale_pow_le_2 (scaled_log_le_log_power hS (by linarith)) hS.log_scale_le_3 (LogarithmicWeights.one_le_ultrascale_height hS) h_loc_1940 hE hρ
    h_le_1001 ho hε0 hε prime_bound_le dedekind_valuation double_le_scaled_pow
  exact hW c ChainMatrixConditions A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 w sc h E ρ o ε U δ hcc hS
    hn hβ h_le_1699 h_loc_17340 h_arg_224 hfm he₀ h_loc_1940 hε0 prime_bound_le h_le_1001 hnum h_lt_879

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
