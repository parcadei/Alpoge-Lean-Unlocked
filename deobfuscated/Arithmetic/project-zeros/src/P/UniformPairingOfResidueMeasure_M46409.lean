module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.SignedPairingFamilyEstimate_M75761
public import P.LeRpowOfLargePower_M31956

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem uniform_pairing_of_residue_measure (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), ResidueCellEstimate w sc q' ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α : σ₀ × Fin (r + 1) => (root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η)
        (residue_box_family r S.st.y q' (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_arg_6316, hN⟩ := WeightedCardinality.signed_pairing_family_estimate hH hT
  obtain ⟨h_arg_1804, hA⟩ := WeightedCardinality.ultrascale_bounds_of_extended_riemann_hypothesis hH hT
  refine ⟨max h_arg_6316 h_arg_1804, fun ce hce => ?_⟩
  obtain ⟨analytic_matrix_data, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max analytic_matrix_data CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max analytic_matrix_data CA) 1) ((le_max_left analytic_matrix_data CA).trans (le_max_left _ _)) A
  obtain ⟨isa_101, hA⟩ := hA (max (max analytic_matrix_data CA) 1) ((le_max_right analytic_matrix_data CA).trans (le_max_left _ _)) A
  refine ⟨max cN isa_101, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382 h_loc_7572 h_le_5742 h_loc_4145 h_le_6587 h21 h_loc_5346 h23 h_loc_19667 S
  exact ⟨hN (max cN isa_101) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382 h_loc_7572 h_le_5742 h_loc_4145 h_le_6587 h21 h_loc_5346 h23 h_loc_19667 S,
    hA (max cN isa_101) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382 h_loc_7572 h_le_5742 h_loc_4145 h_le_6587 h21 h_loc_5346 h23 h_loc_19667 S⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
