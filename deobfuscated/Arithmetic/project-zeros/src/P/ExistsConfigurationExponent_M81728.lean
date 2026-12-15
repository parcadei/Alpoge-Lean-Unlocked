module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ExistsUniformFiniteFamilyBound_M20548
public import P.LogarithmicScaleBounds_M35918
public import P.OneLeUltrascaleHeight_M07607
public import P.NonemptyOfUniformBox_M40270
public import P.ExpIntegerScaleMulLeTwo_M79288
public import P.UltrascalePowerBoundsMono_M20950

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_configuration_exponent (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → 1 ≤ x → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → NumberFieldApproximationData η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (UniformModulusBoxApproximation w sc h η ((indexed_configuration m r Λ × Fin N₀) × Fin κ) (fun α => induced_integer_profile f α.1.1) (2 ^ side)
      (h * (∑ α : (indexed_configuration m r Λ × Fin N₀) × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1.1)) η m 0 (integer_scale η)) *
          (side * Real.log 2) +
        h * Fintype.card ((indexed_configuration m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (log_scale_bound N₀ κ sc.T o) (C * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) := by
  obtain ⟨h_arg_3977, hK⟩ := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.exists_uniform_finite_family_bound hH
  refine ⟨h_arg_3977, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, h_loc_1336⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS h_loc_332 h_loc_18086 hrm hmn hW hf h_le_7624 h_loc_17465
    he h_arg_13526 hY hη hE h_loc_14190 hρ hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow h_lt_879
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have h_ne_zero_1003 : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨h_loc_22210, h_loc_2794, -, -, -⟩ := log_scale_bounds_1 hs hS hcone
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans pol_110 h_loc_2794
  have log_height_linear_family : (0 : ℝ) ≤ h := le_trans zero_le_one h_le_3732
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_11685 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_16353
  have hs₁ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx hc1 hs
  have hS₁ := ultrascale_parameter_bounds_mono hS hc1 le_rfl ((pow_le_pow_right₀ h_le_5806 hc1).trans hS.pow_le) hS.names
  have h_loc_13509 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right h_ne_zero_1003 h_loc_11685) h_loc_332
  have h_loc_480 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_16353 hc1)
      (pow_nonneg (le_trans zero_le_one (one_le_ultrascale_height hs)) _)) hY
  have h_loc_9620 : (((N₀ * κ : ℕ) : ℝ)) * weighted_count_estimate h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.PrimeWeightCounts.weighted_count_estimate_le f E log_height_linear_family hS.coeff_gap_sub_one hS.error_le_inv_two_pow he)
      (Nat.cast_nonneg _)) h_loc_14190
  obtain ⟨S⟩ := h_loc_1336 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ h_loc_13509 h_loc_18086 hrm hmn hW hf
    h_le_7624 h_loc_17465 he h_arg_13526 h_loc_480 hη hE h_loc_9620 hρ hε0 congruent_one_pow h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow h_lt_879
  let e : (indexed_configuration m r Λ × Fin N₀) × Fin κ ≃ indexed_configuration m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := nonempty_of_uniform_box e S
  have hsum : ∑ α : (indexed_configuration m r Λ × Fin N₀) × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1.1)) η m 0 (integer_scale η) =
      ∑ β : indexed_configuration m r Λ × Fin (N₀ * κ), RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f β.1)) η m 0 (integer_scale η) :=
    Equiv.sum_comp e (fun β : indexed_configuration m r Λ × Fin (N₀ * κ) => RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f β.1)) η m 0 (integer_scale η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((indexed_configuration m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_indexed_configuration m r Λ hrm]
    push_cast
    ring
  have h_mem_1581 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((indexed_configuration m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((indexed_configuration m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, h_mem_1581]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_le_5806 hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ log_scale_bound N₀ κ sc.T o := by
    unfold log_scale_bound
    push_cast
    exact le_rfl
  have h_le_8309 : C₁ * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ C * ε + prime_power_residue_family_condition.neg_mul_error_bound sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have h_le_7604 : C₁ * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h_ne_zero_1003 h_loc_3903)
  exact box_approximation_mono S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho h_le_8309 hU h_le_7604

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
