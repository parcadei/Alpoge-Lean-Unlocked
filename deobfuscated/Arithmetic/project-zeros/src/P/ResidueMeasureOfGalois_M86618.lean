module
public import P.ExponentialBoundOfGaloisCondition_M53554
public import P.LocalExponentSumSubCorrection_M52190
public import P.GeometricFiberWeightLeFour_M18680

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def residue_class_measure_condition : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ), kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (domain_weight_vector 𝓔 N) ∧
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * m : ℝ≥0) id (lattice_span_locus_mono 𝓔 N ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
        FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
              (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
              (C * m ^ 3 * √(ε * κ) + prime_power_residue_family_condition.neg_mul_error_bound sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : residue_family G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : marked_geometric_fiber → Inv_100 w (∀ α, ZMod (q α))) (ρ : marked_geometric_fiber → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, FiniteIndexData.dist_le_of_observable_family_close (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (equivariant_residue_action 𝓔 N) (x v)
            (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ v : ℝ≥0) id (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (δ' * √(Fintype.card (residue_family G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : residue_family G κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter (α.1.2, α.2)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le (combine_residue_families_1 (q := fun _ => N₁)) (siegel_family_average ϖ Rx x)
              (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (5 * m + sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0))) (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √(Fintype.card (residue_family G κ m)))

private theorem log_le_of_mul_log_le {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem residue_measure_of_galois (hF : arithmetic_condition_1) (hH : com_125.galois_field_measure_condition) : residue_class_measure_condition := by
  obtain ⟨c₀, h_loc_9143⟩ := exponential_bound_of_galois_condition hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, integral_finset, hc1, hc⟩ := h_loc_9143 ce hce
  obtain ⟨C₀, hu⟩ := exists_ultrascale_threshold c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR h_loc_999 hG h_le_4697 he hT ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 hY hΘ h_loc_16224 theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998
    h_le_1483 N _ hN h_le_5243
  obtain ⟨𝓔, h_arg_9053, hinj, log_height_le_of_size_bound, szp_100⟩ := hc w sc g hR h_loc_999 hG h_le_4697 he hT ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 hY hΘ
    h_loc_16224 theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483 N hN h_le_5243
  refine ⟨𝓔, h_arg_9053, hinj, log_height_le_of_size_bound, fun R hR1 h_le_389 => ?_⟩
  obtain ⟨hs, orbit_height, h_loc_11017⟩ := szp_100 R hR1 h_le_389
  exact ⟨hs, orbit_height, h_loc_11017, hu C c integral_finset hc1 w sc g hR h_loc_999 hG h_le_4697 he hT ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 (log_le_of_mul_log_le (hm.trans hmn) hΘ hY) hΘ h_loc_16224
    theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483 N hN h_le_5243 𝓔 h_arg_9053 hinj log_height_le_of_size_bound R hR1 h_le_389 hs orbit_height h_loc_11017⟩

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
