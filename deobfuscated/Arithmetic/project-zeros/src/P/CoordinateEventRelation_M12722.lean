module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.PairingQuadraticBound_M84256
public import P.ExistsFrameThresholdOfGaloisMeasure_M52893
public import P.FiniteMeasureScaleBounds_M81327
public import P.NormalizeEqSelfOfZero_M27767
public import P.ProjectionActionEqZeroOfLoc_M30268
public import P.RatioLeLocalLifting_M92413
public import P.SiegelUniformizationCompEquiv_M37323
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeSetChoice

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

private theorem coordinate_event_relation {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' bounded_range_condition : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (bounded_range_condition α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) (hU : siegel_uniformization_1 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    siegel_uniformization_1 (fun ω k => residue_family_transform ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (bounded_range_condition k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((bounded_range_condition k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (bounded_range_condition k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := Ari_102.number_field_zeta_condition.ResidueDistributions.siegel_uniformization_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (residue_family_transform ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, residue_family_transform]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact siegel_uniformization_fst_of_prod h1

theorem exists_projector_family_threshold (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1), siegel_uniformization_1 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.prime_pairing (Q j) (w.invariant_pair_value N J X) (w.line_estimate_of_local_max N (ultrascale_ball_weight sc g) Ω (Q j) (A j) X)) →
    ∀ (bounded_range_condition : σ → ℕ) [∀ α, NeZero (bounded_range_condition α)], (∀ α ∈ ch, bounded_range_condition α = prime_incidence_weight Q A α) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (Z : characteristic_locus → reindexed_fiber_set N ch q q'), siegel_uniformization_1 (exi_114 C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.invariant_pair_value N J fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, family_mass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * ultrascale_ball_weight sc g * Real.sqrt Hx ≤
      w.prime_pairing (Q j) y₀ ((ultrascale_ball_weight sc g).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) := by
  obtain ⟨c₀, hR⟩ := exists_frame_threshold_of_galois_measure hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_loc_4049 σ _ _ N a q Ω _ h_le_5518 J ch q' _ m Q A hQ h_loc_21966 hA hyp bounded_range_condition _ h_le_7275 h_loc_21562 C Z h_loc_21661 y₀ ε Hx
    hε hy₀ h_loc_17913 j
  obtain ⟨X₁, E, X', hU, hrm, h_loc_17884, -, -⟩ := ResidueIntegration_3.trivial_reduction_bound N ch q q' bounded_range_condition w C Z h_loc_21661
  have hUV : siegel_uniformization_1 (fun ω k => residue_family_transform ch X₁ E X' k ω) := coordinate_event_relation ch X₁ E X' hU
  have h1 := hyp j (residue_family_transform ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z h_loc_4049 σ N a q Ω h_le_5518 J ch q' bounded_range_condition m Q A hQ h_loc_21966 hA h_le_7275 h_loc_21562 X₁ E X' hU j
  rw [← h_loc_17884] at h2
  have h_loc_9239 : w.invariant_pair_value N J (fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) = w.invariant_pair_value N J (residue_family_transform ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [h_loc_9239] at hy₀
  set y := w.invariant_pair_value N J (residue_family_transform ch X₁ E X') with hy
  set t : ℝ := ultrascale_ball_weight sc g with ht
  set x := t.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C with hx
  have exc_101 : 0 ≤ t := by
    rw [ht]; unfold ultrascale_ball_weight
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.beta_condition.le) (Real.exp_pos _).le
  have hxm : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [hx, Mri_100.residue_weight_eq_succ, projection_action_eq_zero_of_loc w.A.toNormalizedMeasureAction (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_21661).1, mul_zero]
  have key := ((w.A.pl (Q j)).filtration_projection_properties y y₀).2.2.2.2 ((w.A.pl (Q j)).exists_fixed_tripotent_of_idempotent x) ProjectiveKobayashiChain.o
    ((w.A.pl (Q j)).filtration_projection_properties x x).2.1 (w.A.pl (Q j)).map_origin_eq_zero
  simp only [(w.A.pl (Q j)).base_value_eq_zero, sub_zero] at key
  rw [(w.A.pl (Q j)).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hxm] at key
  have hc' : dist y.exists_maximal_ideal_of_valuation y₀.exists_maximal_ideal_of_valuation ≤ dist y y₀ := Mri_100.dist_normalize_le_of_zero (paired_integrals_unit w.A) y y₀
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt h_loc_17913
    rwa [abs_of_nonneg (MetricCone.matrix_norm_nonneg _)] at this
  have hnx : isi_100 x = t * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) := by
    rw [hx, MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ exc_101]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have height_bound_prod : dist y.exists_maximal_ideal_of_valuation y₀.exists_maximal_ideal_of_valuation * isi_100 x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.exists_maximal_ideal_of_valuation y₀.exists_maximal_ideal_of_valuation * (t * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left h_loc_12245 exc_101)
            (mul_nonneg exc_101 (MetricCone.matrix_norm_nonneg _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.prime_pairing (Q j) y x - w.prime_pairing (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold FlatUltrafilterModel.prime_pairing
    exact (le_abs_self _).trans (key.trans height_bound_prod)
  linarith

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.PrimeSetChoice
