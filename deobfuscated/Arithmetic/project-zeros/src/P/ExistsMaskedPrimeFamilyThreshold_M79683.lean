module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ResidueChannelFamilyBound_M03209
public import P.FrameEstimateOfMaskedCoefficients_M14663
public import P.SumLogBoundsLe_M64003

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem exists_masked_prime_family_threshold (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.InvariantPairApproximation sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ResidueCellEstimate w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : characteristic_locus → ZMod (q' α)), siegel_uniformization_1 X →
        |isi_100 ((ζ' α h).Y X) ^ 2 - profile_comparison sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : characteristic_locus → ∀ k : σ × Fin N, ZMod (q k.1), siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R D o ∧
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.prime_pairing (Q j) (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω (Q j) (A j) X)) →
    ∀ (bounded_range_condition : σ → ℕ) [∀ α, NeZero (bounded_range_condition α)], (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (Z : characteristic_locus → reindexed_fiber_set N ch q q'), siegel_uniformization_1 (exi_114 C Z) →
      w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map Z (pre N ch q q' bounded_range_condition y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, family_mass sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨isa_101, hA⟩ := ResidueIntegral_1.exists_projector_integral_threshold hH
  obtain ⟨coordinate_transform, hB⟩ := UniformMeasure.siegel_weighted_fiber_estimate
  refine ⟨max isa_101 coordinate_transform, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ h_loc_17531 h_loc_10738 ζ' hζ' y R D o ε hy hR1
    h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2 m Q A hm hQ h_loc_21966 hL hA' hprim bounded_range_condition _ h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  by_cases hσ : Fintype.card σ = 0
  · exact LocalLogCardinality.frame_estimate_of_masked_coefficients c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' h_loc_17531 h_loc_10738 ζ'
      hζ' y R D o ε hy hR1 h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2 m Q A hm hQ h_loc_21966 hL hA' hprim bounded_range_condition h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  obtain ⟨R₁, D₁, hR₁, hR₁', h_le_6526, h_mem_437, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' h_loc_17531 h_loc_10738 ζ' hζ' y R D o ε hy hR1 h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2
    m Q A hm hQ h_loc_21966 hL hA' hprim bounded_range_condition h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.one_le_z, hmid.valuation_bound_of_transcendental_ratio]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.eight_le_level
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have h_monic_27 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) h_monic_27 Z h_loc_21661.snd _ R₁ D₁ _ hap hR₁ h_le_6526
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have local_valuation_transfer_of_variable_family : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end ExtendedRiemannHypothesis_1.ResidueIntegration_3
