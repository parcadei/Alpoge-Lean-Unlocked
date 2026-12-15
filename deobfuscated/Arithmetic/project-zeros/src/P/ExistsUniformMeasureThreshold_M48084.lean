module

public import P.UltrascaleParameterBounds_M71440
public import P.CubicSplittingHeightBound_M78794
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem exists_uniform_measure_threshold (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → RootEnumerationCertificate)
      (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → sc.n = n → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).AffineRelationSystem m 0 (integer_scale η)) → (∀ α, (b α).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_arg_11968 → h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ) →
    ModularRootFamilyData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968
      em →
    Nonempty (RationalBoxApproximation_1 w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => root_certificate_sub_const (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, RootEnumerationCertificate.wt (rescale_root_certificate (a α) (1 / 2)) η m 0 (integer_scale η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
      (δ₁ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) WeightedIrreducibilityBounds (C * N' * (h_arg_11968 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_arg_3977, C, hC, hc⟩ := exists_uniform_modulus_threshold_1 hH
  refine ⟨h_arg_3977, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em
    hei_103 h_ne_143 h_loc_5483 h_mem_1922 h_le_412 h_loc_18121 h_arg_6735 h_lt_1131 h_loc_20628 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190 h_lt_382 h_loc_7572 h_le_5742 h_loc_4145 h_le_6587
    h21 h_loc_5346 h23 h_loc_19667 h_loc_10886 h_loc_12469 h_loc_8971 h_loc_20446 h_loc_21370 h_le_6153 h31 h32 h_loc_14523 neg_three_quarters_lt_im h_le_2910 h_loc_21707 h_loc_3245 h_le_8507 s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em
    ⟨hei_103, h_ne_143, h_loc_5483, h_mem_1922, h_le_412, h_loc_18121, h_arg_6735, h_lt_1131, h_loc_20628, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190, h_lt_382, h_loc_7572, h_le_5742, h_loc_4145, h_le_6587, h21, h_loc_5346,
      ⟨(h23.some, 0)⟩, h_loc_19667, h_loc_10886, h_loc_12469, h_loc_8971, h_loc_20446, h_loc_21370, h_le_6153, h31, h32, h_loc_14523, neg_three_quarters_lt_im, h_le_2910, h_loc_21707, h_loc_3245, h_le_8507⟩ s

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
