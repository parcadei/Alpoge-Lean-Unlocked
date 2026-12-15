module
public import P.OppositeUnipotentFactorization_M25431
public import P.ResidueCellEstimate_M85243
public import P.ProjCoordinateEq_M26956
public import P.ExistsUniformWeightPowerBound_M38826
public import P.PairingQuadraticBound_M84256
public import P.ExistsFrameThresholdOfGaloisMeasure_M52893
public import P.FiniteMeasureScaleBounds_M81327
public import P.PrimeIncidenceLogBound_M42440
public import P.BoundedParameterSetOfRelation_M68831
public import P.CoordinateEventRelation_M12722
public import P.FrameProjectorBound_M03364
public import P.RankPreservingEvaluationBound_M42909
public import P.SizeLeAddDist_M17219
public import P.SiegelUniformizationCompEquiv_M37323
public import P.RatioLeLocalLifting_M92413
public import P.ExistsRatOfHeightBound_M64312
public import P.SymplecticSimilitudeProductTransport_M95100

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ResidueIntegration_3.ResidueIntegral_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1

theorem residue_channel_family_bound {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' bounded_range_condition : σ → ℕ}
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

theorem family_mass_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ family_mass n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem exists_projector_integral_threshold (hH : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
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
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, family_mass sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.WeightedFiberEstimate (pre N ch q q' bounded_range_condition y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨intermediate_field_matrix_condition_8, intermediate_field_matrix_2, h_arg_7951⟩ := weighted_fiber_estimate_of_masked_bounds
  obtain ⟨pre_100, hI⟩ := PrimeAverage.exists_prime_projector_threshold hH
  obtain ⟨coordinate_transform, hB⟩ := PrimeSetChoice.exists_projector_family_threshold hH
  obtain ⟨cN, h_loc_20711⟩ := LogarithmicWeight.frame_projector_bound intermediate_field_matrix_condition_8 intermediate_field_matrix_2
  refine ⟨max (max (max pre_100 coordinate_transform) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_loc_17531 h_loc_10738 ζ' hζ' y R D o ε hy
    hR1 h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2 m Q A hm hQ h_loc_21966 hL hA' hprim bounded_range_condition _ h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  have h_mem_2316 : pre_100 ≤ c := by omega
  have h_loc_13642 : coordinate_transform ≤ c := by omega
  have hle_103 : cN ≤ c := by omega
  have nor_101 : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.one_le_z
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.valuation_bound_of_transcendental_ratio]
  have h_le_5725 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.eight_le_level
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have h_loc_10337 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h_loc_9933 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have h_loc_16359 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt h_loc_9933
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have h_le_975 : 0 ≤ ultrascale_ball_weight sc g := by
    unfold ultrascale_ball_weight
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.beta_condition.le) (Real.exp_pos _).le
  have ht : ((ultrascale_ball_weight sc g).toNNReal : ℝ) = ultrascale_ball_weight sc g := Real.coe_toNNReal _ h_le_975
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := trivial_reduction_bound N ch q q' bounded_range_condition w C Z h_loc_21661
  have h_loc_5661 : siegel_uniformization_1 (fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) := by
    have e : (fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) = fun ω k => residue_family_transform ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact residue_channel_family_bound ch X₁ E X' hU
  obtain ⟨hyA, h_loc_14963⟩ := hy _ h_loc_5661
  have hC : siegel_uniformization_1 C := h_loc_21661.exists_level_three_translate
  have h_loc_23420 : Ari_102.PrimeLocalAnalysis.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    PrimeSubsetBounds.prime_incidence_log_bound N ch q bounded_range_condition (by linarith) hfr.measure_eq_1 Q A h_le_7275 hL C hC
  have hnx : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [local_value_sq_eq hC.1]
    exact h_loc_23420
  have h_loc_18170 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates hC.1 h_loc_16359 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact h_loc_23420)
  have h_loc_22492 : w.WeightedFiberEstimate ((S ^ 10).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C)
      (LogarithmicWeight.scale_error_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (LogarithmicWeight.height_error_scale S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.WeightedFiberEstimate ((S ^ 10).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.exists_bihomogeneous_coordinates hyr _, by
        rw [MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have h_loc_9363 : (1 : ℝ) ≤ LogarithmicWeight.scale_error_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold LogarithmicWeight.scale_error_term
    have h_loc_9650 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le h_loc_16359 h4
    have hl := Real.log_nonneg h_loc_9650
    have h1 := mul_le_mul h_loc_16359 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le h_le_5725 h2
  have h_le_5827 : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact h_le_5725
    exact_mod_cast this
  have h_le_8561 : o ≤ 1 := h_loc_17390.trans (inv_le_one_of_one_le₀ h_le_5725)
  have h_loc_11844 := h_arg_7951 w (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (LogarithmicWeight.scale_error_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (LogarithmicWeight.height_error_scale S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (ultrascale_ball_weight sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.prime_pairing P (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
      ((ultrascale_ball_weight sc g).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C))
    (y.mean _ h_loc_5661) hyA (valuation_condition_of_local_1 hC.1) hnx h_loc_22492 hR1 h_loc_9933 h_loc_9363
    (by unfold LogarithmicWeight.height_error_scale; positivity) hT h_le_1058 h_le_8561 h_le_5827 (fun P _ => le_rfl)
  have h_loc_4255 : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_loc_16756 : ∑ P ∈ Finset.univ.image Q, Real.log P * w.prime_pairing P (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
        ((ultrascale_ball_weight sc g).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) =
      ∑ j, Real.log (Q j) * w.prime_pairing (Q j) (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
        ((ultrascale_ball_weight sc g).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_loc_2990 : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have h_loc_23063 := hB c h_loc_13642 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ h_loc_21966 hA' hprim bounded_range_condition h_le_7275 h_loc_23331 C Z h_loc_21661
    (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) congruent_one_pow h_loc_14963 hnx
  have h_mem_2059 : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, family_mass sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        ultrascale_ball_weight sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.prime_pairing (Q j) (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
        ((ultrascale_ball_weight sc g).toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (h_loc_23063 j) (h_loc_2990 j)
    linarith
  have hIp := hI c h_mem_2316 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' h_loc_17531 h_loc_10738 ζ' hζ' m Q A hm hQ h_loc_21966 hL
    hA' bounded_range_condition h_le_7275 hcop h_loc_23331 C Z h_loc_21661
  have h_loc_24872 : matrix_family_bilinear_form (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C) (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
      (w.invariant_pair_value N J fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C), matrix_family_pairing_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C)] at hd
    have hm := mul_le_mul h_loc_18170 h_loc_14963 dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have hlo_158 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.exp_le_pow_mul_exp]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.scale_error_le_fourth_pow]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.log_terms_le_fractional_powers.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 nor_101))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have h_loc_9239 := ExtendedRiemannHypothesis_1.LogarithmicPrimeSums.PrimeDistribution_4.ultrafilter_coordinate_approximation w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) hlo_158 he
    (fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) h_loc_5661
  rw [Fintype.card_prod, Fintype.card_fin] at h_loc_9239
  have h_loc_13118 : isi_100 (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Mes_100.siz_101 (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
      (w.invariant_pair_value N J fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)
    have h2 : isi_100 (w.invariant_pair_value N J fun k ω => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact h_loc_9239
    linarith
  obtain ⟨h_le_7490, hRS, h_arg_1666, h_loc_9617⟩ := h_loc_20711 c hle_103 sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, family_mass sc.n (a α))
    (matrix_family_bilinear_form (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction C))
    (isi_100 (y.Y fun ω k => factorization_residue_coordinates N ch q q' bounded_range_condition (C ω, Z ω) k)) hR1 h_le_389 hD1 analytic_norm_bound_eq h_le_1058 h_loc_17390 congruent_one_pow hε2
    (Finset.sum_nonneg fun j _ => h_loc_2990 j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (h_loc_2990 j) (Finset.sum_nonneg fun α _ => family_mass_nonneg _ _)))
    h_loc_24872 (MetricCone.matrix_norm_nonneg _) h_loc_13118
  refine ⟨_, _, h_le_7490, hRS, h_arg_1666, h_loc_9617, ?_⟩
  refine com_125.FlatUltrafilterModel.WeightedFiberEstimate.mono _ h_loc_11844 le_rfl ?_ le_rfl
  rw [h_loc_4255, h_loc_16756, hρ, ht]
  unfold LogarithmicWeight.point_height
  linarith [h_mem_2059]

end ExtendedRiemannHypothesis_1.ResidueIntegration_3.ResidueIntegral_1
