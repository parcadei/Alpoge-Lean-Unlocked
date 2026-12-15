module
public import P.GaloisProfileBaseChangeBound_M98304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

def finite_measure_growth_condition (c₁ c₂ : ℝ) (c : ℕ) : Prop :=
  ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → NumberFieldApproximationData η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → finite_ball_condition w sc h η m 0 (integer_scale η) lo (U + 30 * Real.log sc.T) zc →
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : ultrascale_encoding w sc h η m f e E ρ o ε,
      ∃ S' : ultrascale_encoding w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m f) S.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

theorem finite_condition_mono_right {c₁ c₂ c₂' : ℝ} {c : ℕ} (hc : c₂ ≤ c₂') (hG : finite_measure_growth_condition c₁ c₂ c) : finite_measure_growth_condition c₁ c₂' c := by
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector h_le_4510 h_loc_24500 h_le_229 h_loc_2812
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  exact hG Θ hΘ w sc h η m Λ f e e' G E ρ o ε lo U δ zc a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack
    ((Real.rpow_le_rpow_of_exponent_le h_le_5806 hc).trans iterate_ack_le_higher_ack) a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector h_le_4510 h_loc_24500 h_le_229
    (h_loc_2812.trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 (neg_le_neg hc)))

theorem exists_nonneg_uniform_bound (hG : local_test_condition) (c₁ : ℝ) : ∃ (c₂ : ℝ) (c : ℕ), 0 ≤ c₂ ∧ finite_measure_growth_condition c₁ c₂ c := by
  obtain ⟨c₂, c, h⟩ := hG c₁
  exact ⟨max c₂ 0, c, le_max_right _ _, finite_condition_mono_right (le_max_left _ _) h⟩

def ultrascale_measure_condition (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (cS : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ sc.n → ∀ lo U : ℝ, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    finite_ball_condition w sc h η m 0 (integer_scale η) lo U (m * Real.log 5 + cS * Real.log sc.T)

def level_sequence (e₀ E : ℕ) : ℕ → ℕ := fun s => if s = 0 then e₀ else E

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
