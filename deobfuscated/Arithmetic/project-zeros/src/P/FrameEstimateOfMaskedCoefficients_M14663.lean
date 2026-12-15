module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.BoundedAndZeroSmul_M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.LocalLogCardinality

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem frame_estimate_of_masked_coefficients : ∀ c : ℕ, ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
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
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_loc_17531 h_loc_10738 ζ' hζ' y R D o ε hy hR1
    h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2 m Q A hm hQ h_loc_21966 hL hA' hprim bounded_range_condition _ h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : siegel_uniformization_1 (fun o => factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o)) := by
    let e : (OppositeUnipotentFactorization N ch q bounded_range_condition × reindexed_fiber_set N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := factorization_residue_coordinates N ch q q' bounded_range_condition
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o)) = e ∘ exi_114 C Z := funext fun _ => rfl
    rw [h1]
    exact h_loc_21661.comp (uniform_fibers_of_equiv e)
  have hfix : bou_100 Z (y.Y fun o => factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : OppositeUnipotentFactorization N ch q bounded_range_condition) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact valuation_matrix_const _
  have hpre : filtration_level_condition_bounded_filtration_map Z (pre N ch q q' bounded_range_condition y (S ^ 10).toNNReal C Z) = y.Y fun o => factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o) := by
    simp only [pre, hF, MetricCone.smul_zero_1, MetricCone.box_zero_eq_top]
    exact WeightFiltrationSplitting.filtration_map_eq_self hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have spe_100 : ∀ j, ∑ α ∈ A j, family_mass sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have polynomial_relation_iff : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, spe_100, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.LocalLogCardinality
