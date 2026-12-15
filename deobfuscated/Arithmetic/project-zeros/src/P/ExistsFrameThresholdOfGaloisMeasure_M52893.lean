module
public import P.AdjointInvariantProjector_M93831
public import P.FrameMatrixMulApplyMono_M61320
public import P.PrimeWeightFamilyEstimate_M85794

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem exists_frame_threshold_of_galois_measure (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (ch : Finset σ) (q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (bounded_range_condition α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
      (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)), siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X'))
          (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω (Q j) (A j) (residue_family_transform ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.prime_pairing (Q j) (w.invariant_pair_value N J (residue_family_transform ch X₁ E X'))
        ((ultrascale_ball_weight sc g).toNNReal • w.residue_coordinate_family ch X₁ E) := by
  obtain ⟨c1, h1⟩ := prime_weight_family_bound hH
  obtain ⟨c2, h2⟩ := prime_weight_family_estimate hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' bounded_range_condition _ _ m Q A hQ h_loc_21966 hA h_le_7275 h_loc_21562 X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' bounded_range_condition m Q A hQ h_loc_21966 hA
    h_le_7275 h_loc_21562 X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' bounded_range_condition m Q A hQ h_loc_21966 hA
    h_le_7275 h_loc_21562 X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end ExtendedRiemannHypothesis_1
