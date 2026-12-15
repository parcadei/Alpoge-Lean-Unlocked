module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SkewPairingOfTendsto_M94747
public import P.ProjectiveImageNormSqLePairing_M92182
public import P.ExistsModularWeightCoordinateBound_M61701
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.TwistBijective_M17463
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.SmallResidueSets

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)), siegel_uniformization_1 (fun o => (X o, D o)) →
        dist ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X)
          ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y fun o => twist_equivariant_map (X o) (D o)) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 3) →
      FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := ResidueDensity_2.ske_100 hH
  obtain ⟨C₃, c₃, h_loc_4948⟩ := ModularDistribution_2.exists_modular_weight_coordinate_bound
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q _ h_loc_3705 h_le_3344 J hyp
  classical
  have hlo_156 : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have h_loc_21978 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (hlo_156.trans hE.exists_small_power_specialization.1)
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  by_cases hX : ∃ X : characteristic_locus → EquivariantDomainMap 𝓔 N, siegel_uniformization_1 X
  swap
  · simp only [FiniteIndexData.specialized_height_data, dif_neg hX]
    exact h_le_2983
  obtain ⟨X₀, h_le_5730⟩ := hX
  have h_lt_236 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have integral_finset : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.epsilon_le_one_div_hundred]
  have h_ne_zero_1243 : 0 < sc.T ^ 10 := pow_pos adj_101 10
  have h_loc_17465 : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h_lt_236
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ pol_110 (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.eight_le_level
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos adj_101 (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, h_arg_276⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_ne_zero_1243]
    linarith
  have h_le_5962 : 1 ≤ N₁ := by
    rw [h_arg_276]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have h_loc_17457 : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← h_arg_276, le_div_iff₀ h_ne_zero_1243] at h
    exact h
  have h_loc_2045 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← h_arg_276] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_le_5962
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ h_ne_zero_1243] at h3
    linarith
  obtain ⟨D, h_loc_14607, h_loc_20039⟩ := exists_independent_subset_rank_bound (NormalizedWeightCoordinates κ m → ZMod N₁) h_le_5730.1
  have hXD : siegel_uniformization_1 (fun o => (X₀ o, D o)) := uniform_pair_iff.2 ⟨h_le_5730, h_loc_14607, h_loc_20039.symm⟩
  have hf : Function.Bijective (fun p : EquivariantDomainMap 𝓔 N × (NormalizedWeightCoordinates κ m → ZMod N₁) => (twist_equivariant_map p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((ResidueSums_1.ModularMeasure_10.twist_bijective 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (ResidueSums_1.ModularMeasure_10.twist_bijective 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have h_loc_20584 : siegel_uniformization_1 (fun o => twist_equivariant_map (X₀ o) (D o)) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := (fun o => twist_equivariant_map (X₀ o) (D o))) (E' := D) (siegel_uniformization_1.comp hXD (precomp_bijective_preserves_fiber_condition hf))
  have h_loc_12927 : dist ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := hyp N₁ h_loc_17457 X₀ D hXD
  have hu0 : ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀).mul_volume_ball_le_lintegral_of_circle_average = 0 := (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).mean X₀ h_le_5730
  have h_loc_4743 : bou_100 X₀ ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) := (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).fix X₀ h_le_5730
  have h_loc_2977 : matrix_family_bilinear_form ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 * isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range h_mem_1343 h_loc_15062
      Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J N₁ h_loc_17457 h_loc_2045 X₀ D hXD _ hu0 h_loc_4743
  have hnx : isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_loc_4948 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 Q h_le_3344 J _ h_loc_20584
  have hsq : isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ^ 2 ≤ matrix_family_bilinear_form ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := FiniteDistribution.projective_image_norm_sq_le_pairing (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100) _ h_loc_20584
  have h_loc_6260 : isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) = isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := by
    rw [← FiniteIndexData.siegel_value_eq_of_uniformization (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) X₀ h_le_5730, ← FiniteIndexData.siegel_value_eq_of_uniformization (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) (fun o => twist_equivariant_map (X₀ o) (D o)) h_loc_20584]
  rw [FiniteIndexData.siegel_value_eq_of_uniformization (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) (fun o => twist_equivariant_map (X₀ o) (D o)) h_loc_20584]
  have height_cons_one_le_sum : 0 ≤ isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := dist_nonneg
  have h_loc_24872 : matrix_family_bilinear_form ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ≤ isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) * isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := (abs_le.1 (abs_bilinear_form_le_1 _ _)).2
  have hvx : isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ≤ isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le height_cons_one_le_sum with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, h_loc_24872]) h
  have hsub := (abs_le.1 (pairing_sub_profile_bound ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀))).2
  have hdist : dist ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y X₀) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    rw [dist_comm]
    exact h_loc_12927
  have h_loc_3471 : isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ^ 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 * isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) + isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [h_loc_6260] at h_loc_2977
    linarith
  have h_loc_4200 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h_lt_1240 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have h_loc_12676 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    norm_num
  have neg_three_quarters_lt_im : prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    rw [h_loc_4200, h_lt_1240]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_8534 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101.le _
  have h_le_2853 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := Real.rpow_nonneg adj_101.le _
  have h_mem_1604 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have hb : isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ^ 2 ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)).Y (fun o => twist_equivariant_map (X₀ o) (D o))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) h_le_2853
    have h2 : isi_100 ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => twist_equivariant_map (X₀ o) (D o))) * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 4 :=
      mul_le_mul hnx neg_three_quarters_lt_im h_le_8534 h_mem_1604
    linarith
  have hlo_102 : 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ^ 2 := by
    rw [h_lt_1240, h_loc_12676]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.exists_small_power_specialization.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add adj_101 _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add adj_101, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg adj_101.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero h_le_2983 (hb.trans hlo_102)

end ExtendedRiemannHypothesis_1.Filter.SmallResidueSets
