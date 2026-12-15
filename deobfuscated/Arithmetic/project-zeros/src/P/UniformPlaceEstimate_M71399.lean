module
public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.ExistsEndpointTransferThreshold_M87919
public import P.GaloisIntegralEstimate_M18173
public import P.ExistsScaleThresholdWithParameter_M62891
public import P.ExistsMeasureScaleThreshold_M57026
public import P.ExistsFinitePlaceThreshold_M48872
public import P.ProductMeasureIndependence_M99286

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_endpoint_approximation_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := FiniteMeasure_2.exists_endpoint_transfer_threshold hS (c₁ + 1)
  obtain ⟨coordinate_transform, hB⟩ := FiniteMeasure_2.exists_measure_scale_threshold_1 hS (c₁ + 1)
  obtain ⟨nat_matrix_cast, int_109⟩ := FiniteMeasure_2.exists_finite_place_threshold hS c₁
  refine ⟨max cH (max coordinate_transform nat_matrix_cast), ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz
  have h_mem_1800 : cH ≤ c := (le_max_left _ _).trans hc
  have h_loc_13642 : coordinate_transform ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_loc_5869 : nat_matrix_cast ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_loc_15676 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact int_109 c h_loc_5869 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755
      hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz
  push_neg at h_loc_15676
  obtain ⟨B', hB'⟩ := ResidueAverages.product_measure_independence Q Z h_loc_8499
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_le_scale]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_8075.2.2.2.1
  have continuous_matrix_eq : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_loc_18331
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_loc_20317 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_389 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_loc_11506 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_5025 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_1516 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_1516 (by positivity)
    have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h_le_5354 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have lift_compatibility_1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr polynomial_relation_iff
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_loc_7430 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_loc_7430
  have hlt_200 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hlt_200 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have exists_normalized_moment_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_at_linear_mul_difference : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hlo_173 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : weighted_atlas_transform.Data_1 w.A.M k :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation, z := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)),
      R := fun _ => R, int := fun _ => weighted_atlas_transform.bounded_integral_filtration_of_element R _ }
  have h1 := hH c h_mem_1800 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_mem_1543 h_arg_2908 σ' hσ1
    h_loc_18522 h_arg_3755 hΛ R hR1 h_loc_20317 h_le_389 B' Z hB' s h_le_8393 h_le_951 D₁ h_loc_2606 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c h_loc_13642 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_loc_10017 h_arg_12993 J ν hν hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R
    hR1 h_loc_20317 h_le_389 B' Z hB' e₀ he₀ s h_le_8393 h_le_951 D D₁ h_loc_2606 h_loc_2606 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem uniform_place_estimate_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = gal_200 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ≤ e₀ →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st + lo * family_scale_sum e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := FiniteMeasure_2.galois_integral_estimate hS (c₁ + 1)
  obtain ⟨coordinate_transform, hB⟩ := FiniteMeasure_2.exists_uniform_place_threshold hS (c₁ + 1)
  obtain ⟨nat_matrix_cast, int_109⟩ := FiniteMeasure_2.exists_finite_family_threshold hS c₁
  refine ⟨max cH (max coordinate_transform nat_matrix_cast), ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  have h_mem_1800 : cH ≤ c := (le_max_left _ _).trans hc
  have h_loc_13642 : coordinate_transform ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_loc_5869 : nat_matrix_cast ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_loc_15676 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact int_109 c h_loc_5869 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755
      hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  push_neg at h_loc_15676
  obtain ⟨B', hB'⟩ := ResidueAverages.product_measure_independence Q Z h_loc_8499
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_le_scale]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_8075.2.2.2.1
  have continuous_matrix_eq : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_loc_18331
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_loc_20317 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_389 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_loc_11506 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_5025 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_1516 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_1516 (by positivity)
    have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h_le_5354 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have lift_compatibility_1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr polynomial_relation_iff
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_loc_7430 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_loc_7430
  have hlt_200 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hlt_200 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have exists_normalized_moment_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_at_linear_mul_difference : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hlo_173 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : weighted_atlas_transform.Data_1 w.A.M (k + 1) :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation,
      z := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R (Fin.lastCases (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂ lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) (fun u' => σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u') N).Y (exi_114 B' Z)) u),
      R := fun _ => R, int := fun _ => weighted_atlas_transform.bounded_integral_filtration_of_element R _ }
  have coordinate_height_bound_one : ∀ u : Fin k, D₁.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂ lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_mem_1800 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_mem_1543 h_arg_2908 σ' hσ1
    h_loc_18522 h_arg_3755 hΛ R hR1 h_loc_20317 h_le_389 B' Z hB' s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D₁ h_loc_2606 (fun _ => rfl) coordinate_height_bound_one h_arg_4141 hz2
  have h2 := hB c h_loc_13642 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_loc_10017 h_arg_12993 J ν hν hk h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R
    hR1 h_loc_20317 h_le_389 B' Z hB' e₀ he₀ s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D D₁ h_loc_2606 h_loc_2606 h_arg_4141 h_arg_4141 hDz h_arg_7907 (fun _ => rfl) coordinate_height_bound_one hz2
  linarith


theorem uniform_place_family_bound (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ≤ e₀ →
      k * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := FiniteMeasure_2.exists_scale_threshold_with_parameter hS (c₁ + 1)
  obtain ⟨coordinate_transform, hB⟩ := FiniteMeasure_2.exists_uniform_place_family_bound hS (c₁ + 1)
  obtain ⟨nat_matrix_cast, int_109⟩ := FiniteMeasure_2.exists_finite_support_threshold hS c₁
  refine ⟨max cH (max coordinate_transform nat_matrix_cast), ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J k ν hν hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 hΛ Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  have h_mem_1800 : cH ≤ c := (le_max_left _ _).trans hc
  have h_loc_13642 : coordinate_transform ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_loc_5869 : nat_matrix_cast ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_loc_15676 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact int_109 c h_loc_5869 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755
      hΛ h_loc_15676 Z h_loc_8499 e₀ he₀ s h_le_8393 h_le_951 D h_loc_2606 hDz h_arg_4141 h_arg_7907
  push_neg at h_loc_15676
  obtain ⟨B', hB'⟩ := ResidueAverages.product_measure_independence Q Z h_loc_8499
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_le_scale]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_8075.2.2.2.1
  have continuous_matrix_eq : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_loc_18331
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_loc_20317 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_389 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_loc_11506 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_5025 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_1516 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_1516 (by positivity)
    have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h_le_5354 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have lift_compatibility_1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ continuous_matrix_eq
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr polynomial_relation_iff
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_loc_7430 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_loc_7430
  have hlt_200 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                              linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hlt_200 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have exists_normalized_moment_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_at_linear_mul_difference : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hlo_173 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : weighted_atlas_transform.Data_1 w.A.M (k + 1) :=
    { g := D.g, det := D.det, exists_uniform_weight_relation := D.exists_uniform_weight_relation,
      z := fun u => weighted_atlas_transform.filtration_eq_self_of_bounded R (Fin.lastCases (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) (fun u' => σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u') N).Y (exi_114 B' Z)) u),
      R := fun _ => R, int := fun _ => weighted_atlas_transform.bounded_integral_filtration_of_element R _ }
  have coordinate_height_bound_one : ∀ u : Fin k, D₁.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_mem_1800 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 h_arg_12993 J ν hν hk h_mem_1543 h_arg_2908 σ' hσ1
    h_loc_18522 h_arg_3755 hΛ R hR1 h_loc_20317 h_le_389 B' Z hB' s h_le_8393 h_le_951 D₁ h_loc_2606 (fun _ => rfl) coordinate_height_bound_one h_arg_4141 hz2
  have h2 := hB c h_loc_13642 w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_loc_10017 h_arg_12993 J ν hν hk h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R
    hR1 h_loc_20317 h_le_389 B' Z hB' e₀ he₀ s h_le_8393 h_le_951 D D₁ h_loc_2606 h_loc_2606 h_arg_4141 h_arg_4141 hDz h_arg_7907 (fun _ => rfl) coordinate_height_bound_one hz2
  linarith


end ExtendedRiemannHypothesis_1.BlockNormalForm
