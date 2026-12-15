module

public import P.PrimeResidueTransform_M13618
public import P.InvariantPairFamilyBound_M75976
public import P.SmulPrimeResidueTransform_M85447
public import P.InvariantPairLogModulusBound_M04468
public import P.WeightedFiberPairBound_M52840

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ResidueMeasure_13

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem invariant_pair_approximation_estimate_2 {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    (hst : ∀ α, nonnegative_function_family_bound sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A₁ A₂ : characteristic_locus → ∀ α, ZMod (Q α)) (h₁ : siegel_uniformization_1 (exi_114 X A₁))
    (h₂ : siegel_uniformization_1 (exi_114 X A₂)) {I I₁ : Finset prime_measure_index} (hd : Disjoint I I₁)
    (hI : DependsOn (exi_114 X A₁) (I : Set prime_measure_index)) (hI₁ : DependsOn A₂ (I₁ : Set prime_measure_index)) :
    sc.ω.hol_101 (prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 2) fun P =>
      ∀ E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
        (∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₁)) (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₂)) ≤
          Real.sqrt 2 * isi_100 (prime_residue_transform (w := w) P ρ₀ A₁) + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have hP1 := ModularPeriodPairs.invariant_pair_family_bound_1 aev_102 v wed_100 ρ₀ hρ J hst hg hQ hQ' exh_100 hnm X A₁ h₁
  have hP2 := ModularPeriodPairs.invariant_pair_family_bound_1 aev_102 v wed_100 ρ₀ hρ J hst hg hQ hQ' exh_100 hnm X A₂ h₂
  have hT := PrimeResidueMeasure_2.weighted_fiber_pair_bound aev_102
    (PrimeResidueMeasure_2.invariant_pair_log_modulus_bound aev_102 v ρ₀ hρ J exh_100 hnm X A₁ h₁)
    (PrimeResidueMeasure_2.invariant_pair_log_modulus_bound aev_102 v ρ₀ hρ J exh_100 hnm X A₂ h₂)
  have h_loc_13512 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 8 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 8 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 / 2 := by linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hP1 hP2) hT) h_loc_13512 ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE h_loc_16937
  have d1 := h1 E hE h_loc_16937
  have d2 := h2 E hE h_loc_16937
  have to_homogeneous_elimination_data := PrimeResidueMeasure_2.independent_residue_observables (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_loc_1503 : dist ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A₁))
      ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A₂)) ≤
      dist (prime_residue_transform (w := w) P ρ₀ A₁) (prime_residue_transform (w := w) P ρ₀ A₂) := by
    rw [(w.core P).coordinate_map_isometry.dist_eq]
    calc _ ≤ dist (fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v) (fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v) +
          dist (prime_residue_transform (w := w) P ρ₀ A₁) (prime_residue_transform (w := w) P ρ₀ A₂) := dist_translate_scaled_sum _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.map_105 P (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₁)))
    ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A₁))
    ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A₂))
    (w.A.map_105 P (siegel_family_statistic v ρ₀ (product_siegel_family ρ₀ J) (exi_114 X A₂)))
  rw [dist_comm ((w.core P).exi_102 (fiber_residue_weight P sc.n (radius_weighted_sign_order_data ρ₀ g) E v ⊞₂ prime_residue_transform P ρ₀ A₂))] at h4
  linarith

end ExtendedRiemannHypothesis_1.complex_period_condition.ResidueMeasure_13
