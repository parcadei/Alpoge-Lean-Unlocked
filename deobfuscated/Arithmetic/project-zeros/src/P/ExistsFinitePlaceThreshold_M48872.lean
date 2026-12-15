module

public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.NormLeAddMulOfLe_M47371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.ResidueMeasure_10

theorem exists_finite_place_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_9143⟩ := exists_measure_scale_threshold hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz
  obtain ⟨house_zero_2, hε, hb, -⟩ := h_loc_9143 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_arg_12993 J σ' h_loc_18522 h_loc_15676 Z h_loc_8499
  obtain ⟨hsq, con_105, -, -⟩ := stage_weights_eq_zero e sc.n house_zero_2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hlt_200 : 0 ≤ hi := by linarith
  have congruent_one_pow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, isi_100 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, isi_100 (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_add_mul_of_le (hDz u) (hε _ (h_arg_2908 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg hlt_200 (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := small_norm_scale_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul (by linarith) c₁) congruent_one_pow (hε s h_le_8393)
    (hb s h_le_8393) hlt_200 h_arg_3755 hS
  rw [hsq, con_105]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hlt_200 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem exists_finite_family_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = gal_200 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ≤ e₀ →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st + lo * family_scale_sum e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_9143⟩ := exists_measure_scale_threshold hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  obtain ⟨house_zero_2, hε, hb, h_loc_17884⟩ := h_loc_9143 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_arg_12993 J σ' h_loc_18522 h_loc_15676 Z h_loc_8499
  obtain ⟨hsq, con_105, height_linear_forms_le, h_loc_20566⟩ := stage_weights_eq_zero e sc.n house_zero_2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hle_130 : 0 ≤ lo := by linarith
  have hlt_200 : 0 ≤ hi := by linarith
  have congruent_one_pow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, isi_100 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, isi_100 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_add_mul_of_le (hDz u) (hε _ (h_arg_2908 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_le_add_mul_of_le h_arg_7907 (h_loc_17884 (fun z π => e.finite_polynomial_system_estimate v z (e.up π)))
    rw [Real.coe_toNNReal _ hle_130] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := small_norm_scale_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul (by linarith) c₁) congruent_one_pow (hε s h_le_8393)
    (hb s h_le_8393) hlt_200 h_arg_3755 hS
  rw [hsq, con_105, height_linear_forms_le]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hlt_200 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem exists_finite_support_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ≤ e₀ →
      k * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_9143⟩ := exists_measure_scale_threshold hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  obtain ⟨house_zero_2, hε, hb, h_loc_17884⟩ := h_loc_9143 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_arg_12993 J σ' h_loc_18522 h_loc_15676 Z h_loc_8499
  obtain ⟨hsq, con_105, height_linear_forms_le, h_loc_20566⟩ := stage_weights_eq_zero e sc.n house_zero_2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hle_130 : 0 ≤ lo := by linarith
  have hlt_200 : 0 ≤ hi := by linarith
  have congruent_one_pow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, isi_100 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, isi_100 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_add_mul_of_le (hDz u) (hε _ (h_arg_2908 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_le_add_mul_of_le h_arg_7907 (h_loc_17884 (fun z x => z (residue_coordinate_index e x)))
    rw [Real.coe_toNNReal _ hlt_200] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := small_norm_scale_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul (by linarith) c₁) congruent_one_pow (hε s h_le_8393)
    (hb s h_le_8393) hlt_200 h_arg_3755 hS
  rw [hsq, h_loc_20566]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hlt_200 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
