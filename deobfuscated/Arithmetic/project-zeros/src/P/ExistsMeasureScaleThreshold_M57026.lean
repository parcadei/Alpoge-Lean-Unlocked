module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.ResidueCancellationEstimate_M24607
public import P.ObservableRelationComp_M63235
public import P.NonzeroMinorCoordinateBound_M74900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_measure_scale_threshold_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) → (∀ u, D₁.g u = gal_200 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
        matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_4613⟩ := ResidueMeasure.exists_large_measure_exponent hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R hR1 h_le_389 h_loc_21996 B' Z h_mem_481 e₀ he₀ s h_le_8393 hs D D₁ h_loc_2606 h_arg_3090 hDz h_arg_3667 h_arg_7796
  obtain ⟨hU, hA1, hA2, complex_derivative_eq, matrix_differential_eq, hF, h_loc_20310, h_loc_3372, h_loc_4254, h_le_3600, h_le_6697, hT, hε0, congruent_one_pow⟩ :=
    h_loc_4613 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_loc_10017 h_arg_12993 J σ' hσ1 h_loc_18522 R h_le_389 B' Z h_mem_481
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.snd_projection_condition (Φ := Box Q) (Γ := Box N))
  have hB : siegel_uniformization_1 B' := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_loc_8476, h_arg_13559, h_arg_4804, -⟩ := hU s h_le_8393
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_6533 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ≤
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := IndependentSumNormalForm.local_test_le_add_dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
      ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    linarith
  have one_sub_commutes_ad : bou_100 B' (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := (box_cone_and_is_closed_of_bounded_parameters B').1.smul σ' _ (bounded_parameter_set_of_loc hB.1)
  have outside_exceptional_primes : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      isi_100 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := FiniteMeasureSums_1.norm_le_norm_add_dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have e2 := IndependentSumNormalForm.cone_sum_le_add (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    rw [gauss_valuation_smul, gauss_valuation_smul] at e2
    have spe_100 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_6533
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hF h_le_6533
    linarith
  have h_loc_7430 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_loc_4254 h_loc_7430
  have h1 : ∀ u, dist (D₁.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [h_arg_7796 u]; exact (hU (ν u) (h_arg_2908 u)).2.2.2
  have core := FiniteMeasureBounds_3.uniform_joint_comparison (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs h_mem_481 D D₁ h_loc_2606 h_arg_3090
    (fun u => σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) (fun _ => σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    (fun u => (box_cone_and_is_closed_of_bounded_parameters Z).1.smul σ' _ ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).fix Z int_109)) (fun _ => one_sub_commutes_ad) hDz h1
    ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z)
    ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).fix Z int_109) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).mean Z int_109) h_loc_8476
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_loc_12245 : isi_100 (D₁.exi_107.exi_113 ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := IndependentSumNormalForm.exceptional_fiber_norm_le D₁ hp0
    have e2 : ∑ u, isi_100 (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => outside_exceptional_primes (ν u) (h_arg_2908 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have spe_100 : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have ball_subset_of_local_bounds := FiniteMeasureBounds_3.quadratic_scale_error_bound_1 (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    val_151 (Nat.cast_nonneg k) (by linarith) (matrix_norm_nonneg _) h_arg_13559 h_arg_4804 hA1 hA2 complex_derivative_eq matrix_differential_eq h_le_6697 hε0.le congruent_one_pow h_loc_6586 hT he₀
    (by norm_num) (by norm_num) (matrix_norm_nonneg _) hnx (by rw [hsum]) h_loc_12245
  linarith

theorem exists_uniform_place_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = gal_200 (ν u)) → D.g (Fin.last k) = gal_200 v → D₁.g (Fin.last k) = gal_200 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      D₁.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂
        lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) →
        matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_4613⟩ := ResidueMeasure.exists_large_measure_exponent hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R hR1 h_le_389 h_loc_21996 B' Z h_mem_481 e₀ he₀ s h_le_8393 hs v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D D₁ h_loc_2606 h_arg_3090 h_arg_4141 h_arg_8429 hDz h_arg_7907
    h_arg_3667 h_arg_7796 h_arg_1333
  obtain ⟨hU, hA1, hA2, complex_derivative_eq, matrix_differential_eq, hF, h_loc_20310, h_loc_3372, h_loc_4254, h_le_3600, h_le_6697, hT, hε0, congruent_one_pow⟩ :=
    h_loc_4613 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_loc_10017 h_arg_12993 J σ' hσ1 h_loc_18522 R h_le_389 B' Z h_mem_481
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.snd_projection_condition (Φ := Box Q) (Γ := Box N))
  have hB : siegel_uniformization_1 B' := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_loc_8476, h_arg_13559, h_arg_4804, -⟩ := hU s h_le_8393
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_6533 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ≤
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := IndependentSumNormalForm.local_test_le_add_dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
      ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    linarith
  have one_sub_commutes_ad : bou_100 B' (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := (box_cone_and_is_closed_of_bounded_parameters B').1.smul σ' _ (bounded_parameter_set_of_loc hB.1)
  have outside_exceptional_primes : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      isi_100 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := FiniteMeasureSums_1.norm_le_norm_add_dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have e2 := IndependentSumNormalForm.cone_sum_le_add (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    rw [gauss_valuation_smul, gauss_valuation_smul] at e2
    have spe_100 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_6533
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hF h_le_6533
    linarith
  have h_loc_7430 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_loc_4254 h_loc_7430
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have exc_101 : 0 ≤ lo := by linarith
  have exists_spanning_coordinates : 4 * lo ≤ k * σ' := by linarith
  have hn1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ≤ sc.T := h_loc_20310 (fun (z : Box N) π => e.finite_polynomial_system_estimate v z (e.up π))
  have hn2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) ≤ sc.T := h_loc_3372 (fun (z : Box Q) π => e.finite_polynomial_system_estimate v z (e.up π))
  have h_loc_10868 : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ exc_101]
    have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
    have e1 := mul_le_mul_of_nonneg_left h_le_3600 exc_101
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hne_106
    linarith
  have hlast := ResidueMeasure.paired_valuation_matrix_bound (FiniteMeasureSums_1.local_comp int_109.1 (fun (z : Box N) π => e.finite_polynomial_system_estimate v z (e.up π))) (FiniteMeasureSums_1.local_comp hB.1 (fun (z : Box Q) π => e.finite_polynomial_system_estimate v z (e.up π)))
    (by linarith) hε0 congruent_one_pow hn1 hn2 lo.toNNReal h_loc_10868
  obtain ⟨ν', h_loc_13273, h_arg_8882⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [h_arg_8882, h_loc_13273] at hab; exact absurd hab.symm (h_lt_346 j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [h_arg_8882, h_loc_13273] at hab; exact absurd hab (h_lt_346 i)
      | cast j => rw [h_loc_13273, h_loc_13273] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_arg_8882]; exact intermediate_field_valuation_condition_holds_3
    | cast j => rw [h_loc_13273]; exact hs j
  have h_loc_17149 : ∀ u, D.g u = gal_200 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_arg_8882]; exact h_arg_4141
    | cast j => rw [h_loc_13273]; exact h_loc_2606 j
  have h_loc_22095 : ∀ u, D₁.g u = gal_200 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_arg_8882]; exact h_arg_8429
    | cast j => rw [h_loc_13273]; exact h_arg_3090 j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z))
      (fun u => σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨ApproximateQuadraticForm, h_loc_16099, hQl⟩ : ∃ ApproximateQuadraticForm : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, ApproximateQuadraticForm u.castSucc = σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ∧
      ApproximateQuadraticForm (Fin.last k) = lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B'))
      (fun _ => σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_arg_6049, h_loc_23814, h_loc_24801⟩ : ∃ h_arg_6049 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_arg_6049 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_arg_6049 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, bou_100 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact FiniteMeasureSums_1.bounded_parameter_smul_comp int_109.1 (fun (z : Box N) π => e.finite_polynomial_system_estimate v z (e.up π)) _
    | cast j => rw [hPc j]; exact (box_cone_and_is_closed_of_bounded_parameters Z).1.smul σ' _ ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν j) N).fix Z int_109)
  have hQ : ∀ u, bou_100 B' (ApproximateQuadraticForm u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact FiniteMeasureSums_1.bounded_parameter_smul_comp hB.1 (fun (z : Box Q) π => e.finite_polynomial_system_estimate v z (e.up π)) _
    | cast j => rw [h_loc_16099 j]; exact one_sub_commutes_ad
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_arg_7907
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ ApproximateQuadraticForm u) ≤ h_arg_6049 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_loc_24801, h_arg_1333]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ exc_101]
      linarith
    | cast j => rw [hPc j, h_loc_16099 j, h_loc_23814 j, h_arg_7796 j]; exact (hU (ν j) (h_arg_2908 j)).2.2.2
  have core := FiniteMeasureBounds_3.uniform_joint_comparison hν' hs' h_mem_481 D D₁ h_loc_17149 h_loc_22095 P ApproximateQuadraticForm hP hQ h0 h1
    ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z)
    ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).fix Z int_109) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).mean Z int_109) h_loc_8476
  have h_loc_14656 : ∀ j : Fin k, isi_100 (D₁.z j.castSucc) ≤ h_arg_6049 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_loc_16099 j, h_loc_23814 j] at e1
    rw [h_loc_23814 j]
    exact outside_exceptional_primes (ν j) (h_arg_2908 j) _ e1
  have h_le_6796 : isi_100 (D₁.z (Fin.last k)) ≤ h_arg_6049 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := FiniteMeasureSums_1.norm_le_norm_add_dist (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ ApproximateQuadraticForm (Fin.last k))
    have e2 := IndependentSumNormalForm.cone_sum_le_add (P (Fin.last k)) (ApproximateQuadraticForm (Fin.last k))
    have spe_100 : isi_100 (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, gauss_valuation_smul, Real.coe_toNNReal _ exc_101]; exact mul_le_mul_of_nonneg_left hn1 exc_101
    have finite_prime_condition_of_max_valuation_diff : isi_100 (ApproximateQuadraticForm (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, gauss_valuation_smul, Real.coe_toNNReal _ exc_101]; exact mul_le_mul_of_nonneg_left hn2 exc_101
    linarith [h1 (Fin.last k)]
  have sums_1 := FiniteMeasureSums_1.weighted_endpoint_sum_bound h_arg_6049 (fun u => isi_100 (D₁.z u)) h_le_6533 hε0.le adj_101 exc_101 exists_spanning_coordinates h_loc_23814 h_loc_24801 h_loc_14656 h_le_6796
  have h_loc_12245 := (IndependentSumNormalForm.exceptional_fiber_norm_le D₁ hp0).trans sums_1.2
  have ball_subset_of_local_bounds := FiniteMeasureBounds_3.quadratic_scale_error_bound_1 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) val_151 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (matrix_norm_nonneg _) h_arg_13559 h_arg_4804 hA1 hA2
    complex_derivative_eq matrix_differential_eq h_le_6697 hε0.le congruent_one_pow h_loc_6586 hT he₀ (by norm_num) (by norm_num) (matrix_norm_nonneg _) hnx sums_1.1 h_loc_12245
  linarith

theorem exists_uniform_place_family_bound (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = gal_200 (ν u)) → D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
      D₁.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      D₁.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂
        hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) →
        matrix_family_bilinear_form (D₁.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) := by
  obtain ⟨c₀, -, h_loc_4613⟩ := ResidueMeasure.exists_large_measure_exponent hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_loc_10017 h_arg_12993 J k ν hν hk
    h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3755 R hR1 h_le_389 h_loc_21996 B' Z h_mem_481 e₀ he₀ s h_le_8393 hs D D₁ h_loc_2606 h_arg_3090 h_arg_4141 h_arg_8429 hDz h_arg_7907
    h_arg_3667 h_arg_7796 h_arg_1333
  obtain ⟨hU, hA1, hA2, complex_derivative_eq, matrix_differential_eq, hF, h_loc_20310, h_loc_3372, h_loc_4254, h_le_3600, h_le_6697, hT, hε0, congruent_one_pow⟩ :=
    h_loc_4613 c hc w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_loc_10017 h_arg_12993 J σ' hσ1 h_loc_18522 R h_le_389 B' Z h_mem_481
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.snd_projection_condition (Φ := Box Q) (Γ := Box N))
  have hB : siegel_uniformization_1 B' := siegel_uniformization_1.comp h_mem_481 (FiniteIndexData.fst_satisfies_prime_condition (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_loc_8476, h_arg_13559, h_arg_4804, -⟩ := hU s h_le_8393
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_6533 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : isi_100 ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ≤
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := IndependentSumNormalForm.local_test_le_add_dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))
      ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    linarith
  have one_sub_commutes_ad : bou_100 B' (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := (box_cone_and_is_closed_of_bounded_parameters B').1.smul σ' _ (bounded_parameter_set_of_loc hB.1)
  have outside_exceptional_primes : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      isi_100 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := FiniteMeasureSums_1.norm_le_norm_add_dist y (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z ⊞₂ σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have e2 := IndependentSumNormalForm.cone_sum_le_add (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) (σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    rw [gauss_valuation_smul, gauss_valuation_smul] at e2
    have spe_100 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_6533
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left hF h_le_6533
    linarith
  have h_loc_7430 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_loc_4254 h_loc_7430
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have exc_101 : 0 ≤ hi := by linarith
  have exists_spanning_coordinates : 4 * hi ≤ k * σ' := by linarith
  have hn1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ≤ sc.T := h_loc_20310 (fun (z : Box N) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x))
  have hn2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ sc.T := h_loc_3372 (fun (z : Box Q) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x))
  have h_loc_10868 : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ exc_101]
    have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
    have e1 := mul_le_mul_of_nonneg_left h_le_3600 exc_101
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hne_106
    linarith
  have hlast := ResidueMeasure.paired_valuation_matrix_bound (FiniteMeasureSums_1.local_comp int_109.1 (fun (z : Box N) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x))) (FiniteMeasureSums_1.local_comp hB.1 (fun (z : Box Q) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x)))
    (by linarith) hε0 congruent_one_pow hn1 hn2 hi.toNNReal h_loc_10868
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z))
      (fun u => σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨ApproximateQuadraticForm, h_loc_16099, hQl⟩ : ∃ ApproximateQuadraticForm : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, ApproximateQuadraticForm u.castSucc = σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ∧
      ApproximateQuadraticForm (Fin.last k) = hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B'))
      (fun _ => σ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_arg_6049, h_loc_23814, h_loc_24801⟩ : ∃ h_arg_6049 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_arg_6049 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_arg_6049 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, bou_100 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact FiniteMeasureSums_1.bounded_parameter_smul_comp int_109.1 (fun (z : Box N) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x)) _
    | cast j => rw [hPc j]; exact (box_cone_and_is_closed_of_bounded_parameters Z).1.smul σ' _ ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν j) N).fix Z int_109)
  have hQ : ∀ u, bou_100 B' (ApproximateQuadraticForm u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact FiniteMeasureSums_1.bounded_parameter_smul_comp hB.1 (fun (z : Box Q) (x : Pl ⊕ h_arg_11590) => z (residue_coordinate_index e x)) _
    | cast j => rw [h_loc_16099 j]; exact one_sub_commutes_ad
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_arg_7907
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ ApproximateQuadraticForm u) ≤ h_arg_6049 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_loc_24801, h_arg_1333]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ exc_101]
      linarith
    | cast j => rw [hPc j, h_loc_16099 j, h_loc_23814 j, h_arg_7796 j]; exact (hU (ν j) (h_arg_2908 j)).2.2.2
  have core := MatrixMeasure_4.injective_frequency_trace_bound hν hs h_mem_481 D D₁ h_loc_2606 h_arg_3090 h_arg_4141 h_arg_8429 P ApproximateQuadraticForm hP hQ h0 h1
    ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z)
    ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).fix Z int_109) ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).mean Z int_109) h_loc_8476
  have h_loc_14656 : ∀ j : Fin k, isi_100 (D₁.z j.castSucc) ≤ h_arg_6049 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_loc_16099 j, h_loc_23814 j] at e1
    rw [h_loc_23814 j]
    exact outside_exceptional_primes (ν j) (h_arg_2908 j) _ e1
  have h_le_6796 : isi_100 (D₁.z (Fin.last k)) ≤ h_arg_6049 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := FiniteMeasureSums_1.norm_le_norm_add_dist (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ ApproximateQuadraticForm (Fin.last k))
    have e2 := IndependentSumNormalForm.cone_sum_le_add (P (Fin.last k)) (ApproximateQuadraticForm (Fin.last k))
    have spe_100 : isi_100 (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, gauss_valuation_smul, Real.coe_toNNReal _ exc_101]; exact mul_le_mul_of_nonneg_left hn1 exc_101
    have finite_prime_condition_of_max_valuation_diff : isi_100 (ApproximateQuadraticForm (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, gauss_valuation_smul, Real.coe_toNNReal _ exc_101]; exact mul_le_mul_of_nonneg_left hn2 exc_101
    linarith [h1 (Fin.last k)]
  have sums_1 := FiniteMeasureSums_1.weighted_endpoint_sum_bound h_arg_6049 (fun u => isi_100 (D₁.z u)) h_le_6533 hε0.le adj_101 exc_101 exists_spanning_coordinates h_loc_23814 h_loc_24801 h_loc_14656 h_le_6796
  have h_loc_12245 := (IndependentSumNormalForm.exceptional_fiber_norm_le D₁ hp0).trans sums_1.2
  have ball_subset_of_local_bounds := FiniteMeasureBounds_3.quadratic_scale_error_bound_1 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) val_151 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (matrix_norm_nonneg _) h_arg_13559 h_arg_4804 hA1 hA2
    complex_derivative_eq matrix_differential_eq h_le_6697 hε0.le congruent_one_pow h_loc_6586 hT he₀ (by norm_num) (by norm_num) (matrix_norm_nonneg _) hnx sums_1.1 h_loc_12245
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
