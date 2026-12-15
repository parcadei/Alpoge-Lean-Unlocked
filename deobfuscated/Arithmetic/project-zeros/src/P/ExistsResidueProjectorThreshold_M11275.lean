module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FiniteMeasureScaleBoundsMono_M00006
public import P.BoundedOfBoundedComp_M35056
public import P.IndexedResidueErrorEstimate_M60625
public import P.BoundedFiltrationMapAbsorb_M50969
public import P.CoordinateEventRelation_M57587
public import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem exists_residue_projector_threshold (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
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
    ∀ (bounded_range_condition : σ → ℕ) [∀ α, NeZero (bounded_range_condition α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (bounded_range_condition α) P) →
      (∀ α ∈ ch, (bounded_range_condition α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : characteristic_locus → OppositeUnipotentFactorization N ch q bounded_range_condition) (Z : characteristic_locus → reindexed_fiber_set N ch q q'), siegel_uniformization_1 (exi_114 C Z) →
      dist (filtration_level_condition_bounded_filtration_map Z (pre N ch q q' bounded_range_condition y (S ^ 10).toNNReal C Z))
          ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
            (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := RationalUltrafilter.exists_uniform_ball_estimate hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_loc_4049 σ _ _ N a q Ω _ h_le_5518 J M hM h_loc_5093 h_arg_14174 ch q' _ h5 h_loc_10235 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_loc_10976 h_le_1001 ho hε0 congruent_one_pow bounded_range_condition _ hcop h_loc_23331 C Z h_loc_21661
  obtain ⟨X₁, E, X', hU, hrm, h_loc_17884, hch, hoff⟩ := ResidueIntegration_3.trivial_reduction_bound N ch q q' bounded_range_condition w C Z h_loc_21661
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have h_loc_2220 : (100 : ℝ) ≤ S := h_loc_4049.one_le_z.trans h_loc_4049.valuation_bound_of_transcendental_ratio
  have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_5827 : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (residue_family_transform ch X₁ E X' k) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have h_loc_10156 : siegel_uniformization_1 (fun o => (X₁ k o, E k o, X' k o)) :=
      ((joint_iff_marginals_and_independence (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z h_loc_4049 (a k.1) (h_le_5518.tiles k.1) (q k.1) (h_le_5518.measure_eq_1 k.1) (J k.1) (M k.1)
      (hM k.1) (h_loc_5093 k.1) (h_arg_14174 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (bounded_range_condition k.1) (hcop k.1 hk)
      (h_loc_23331 k.1 hk) (X₁ k) (E k) (X' k) h_loc_10156).2 ρ h_le_5827
    have hrv : residue_family_transform ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((bounded_range_condition k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [residue_family_transform, if_pos hk]
    rw [hrv]
    exact h1
  have height_bound_prod := ResidueDistribution_6.indexed_residue_error_estimate J ζ' X₁ E X' hU ρ (by positivity) hδ
  have local_valuation_transfer_of_variable_family := ResidueDistribution_6.indexed_fiber_approximation J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have h_loc_3192 : siegel_uniformization_1 (fun ω k => residue_family_transform ch X₁ E X' k ω) := ResidueDistribution_6.coordinate_event_relation X₁ E X' hU
  have h_loc_14963 := (hy (fun ω k => residue_family_transform ch X₁ E X' k ω) h_loc_3192).2
  have h_loc_22812 : (fun o => ResidueIntegration_3.factorization_residue_coordinates N ch q q' bounded_range_condition (C o, Z o)) = fun o k => residue_family_transform ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : ResidueIntegration_3.pre N ch q q' bounded_range_condition y ρ C Z =
      y.Y (fun o k => residue_family_transform ch X₁ E X' k o) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E := by
    unfold ResidueIntegration_3.pre
    rw [h_loc_22812, h_loc_17884]
  have hcan := ResidueDistribution_6.bounded_filtration_map_absorb (w := w)
    (Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
      (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)) C Z h_loc_21661 ρ
  have form_nonneg_of_mem : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have h_loc_6700 : (100 : ℝ) ≤ S ^ 20 := h_loc_2220.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h_loc_6700 (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.invariant_pair_value N J (residue_family_transform ch X₁ E X') ⊞₂ ρ • w.residue_coordinate_family ch X₁ E)
      ((prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt form_nonneg_of_mem]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := height_bound_prod
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key form_nonneg_of_mem
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => residue_family_transform ch X₁ E X' k o) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E)
      (w.invariant_pair_value N J (residue_family_transform ch X₁ E X') ⊞₂ ρ • w.residue_coordinate_family ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (Ari_102.PrimeLocalAnalysis.ModularMeasure_3.uniform_pair_bounded_comparison _ _ _).trans h_loc_14963
  calc dist (filtration_level_condition_bounded_filtration_map Z (ResidueIntegration_3.pre N ch q q' bounded_range_condition y ρ C Z))
        ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
          (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z)
      = dist (filtration_level_condition_bounded_filtration_map Z (ResidueIntegration_3.pre N ch q q' bounded_range_condition y ρ C Z))
        (filtration_level_condition_bounded_filtration_map Z ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
          (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C)) := by
        rw [hcan]
    _ ≤ dist (ResidueIntegration_3.pre N ch q q' bounded_range_condition y ρ C Z)
        ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toInv_100)
          (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toInv_100)).Y Z ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) :=
        Ari_102.PrimeLocalAnalysis.ModularMeasure_3.dist_filtration_map_le_1 Z _ _
    _ ≤ dist (y.Y (fun o k => residue_family_transform ch X₁ E X' k o) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E)
          (w.invariant_pair_value N J (residue_family_transform ch X₁ E X') ⊞₂ ρ • w.residue_coordinate_family ch X₁ E) +
        dist (w.invariant_pair_value N J (residue_family_transform ch X₁ E X') ⊞₂ ρ • w.residue_coordinate_family ch X₁ E)
          ((prime_power_fiber_scaling_finset_sum Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.residue_coordinate_family ch X₁ E) := by
        rw [hpre, h_loc_17884, local_valuation_transfer_of_variable_family]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end ExtendedRiemannHypothesis_1.ResidueIntegration_3
