module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.SiegelProjectionBound_M30320
public import P.ExistsCommonModulusApproximation_M29802
public import P.ExistsCommonNumberFieldExtension_M47619
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem inv_cube_add_sqrt_le {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have adj_101 : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have exc_101 : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh exc_101
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT exc_101
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have h_le_5982 : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) adj_101.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ adj_101 h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add h_le_5982 hs
    _ = 3 / T := by ring

theorem six_div_scale_le_error (sc : RationalUltrascale) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have h_loc_18083 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlo_156 : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← h_loc_18083]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add adj_101, Real.rpow_one]
  rw [div_le_iff₀ adj_101, mul_comm, ← hsplit]
  linarith

theorem log_modulus_representation_bound {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (com_125.entropy_le_log_card_of_loc hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem residue_family_of_weight_coordinates {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : NormalizedWeightCoordinates κ m, Inv_100 w (ZMod (Q α.2))) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q)
    (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (h : siegel_uniformization_1 (exi_114 B X)) :
    (combine_invariant_families (N := N) 𝓔 J).Y X =
      filtration_level_condition_bounded_filtration_map X ((Inv_100.wei_100 J).Y (fun o => scale_valuation_representation 1 (B o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := by
  refine (Inv_100.proj_coordinate_eq (FiniteIndexData.square_corner_bounds_map (1 : ℝ≥0) Prod.fst (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N =>
    scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite (Inv_100.wei_100 J))) B X h).trans ?_
  show filtration_level_condition_bounded_filtration_map X ((FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite
    (Inv_100.wei_100 J)).Y (exi_114 B X) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (exi_114 B X o).1)) = _
  rw [one_smul]
  rfl

theorem invariant_siegel_family_change_modulus {w : com_125.FlatUltrafilterModel} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q)) (P₂ : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q₂)) {B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q} {X : characteristic_locus → EquivariantDomainMap 𝓔 N}
    {V : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q₂} (hBX : siegel_uniformization_1 (exi_114 B X)) (h_loc_10340 : siegel_uniformization_1 V) (hV : Indep V (exi_114 B X)) {t : ℝ}
    (hd : ∀ D : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q₂, siegel_uniformization_1 (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => scale_valuation_representation 1 (B o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction D)
        (P₂.Y (fun o => scale_valuation_representation 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          witt_lift_matrix_condition w.A.toNormalizedMeasureAction D) ≤ t)
    (hip : matrix_family_bilinear_form (P.Y (fun o => scale_valuation_representation 1 (B o) (X o))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ t) :
    dist (filtration_level_condition_bounded_filtration_map X (P.Y (fun o => scale_valuation_representation 1 (B o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B))
      (filtration_level_condition_bounded_filtration_map X (P₂.Y (fun o => scale_valuation_representation 1 (V o) (X o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : siegel_uniformization_1 X := FiniteMeasureModels.uniformization_right hBX
  have h_le_6203 : Indep V X := hV.mono (FiniteMeasureModels.random_variable_relation_refl V) (FiniteMeasureModels.coordinate_pair_relation B X)
  have h_loc_22007 : siegel_uniformization_1 (exi_114 V X) := uniform_pair_iff.2 ⟨h_loc_10340, hX, h_le_6203⟩
  obtain ⟨ι, hι⟩ : ∃ ι : has_bounded_valuation_representation (κ := κ) Q → has_bounded_valuation_representation (κ := κ) Q₂,
      ι = fun (b : has_bounded_valuation_representation (κ := κ) Q) (α : NormalizedWeightCoordinates κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have h_loc_3782 : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : siegel_uniformization_1 fun o => (B o, X o, D o) := by
    let e : has_bounded_valuation_representation (κ := κ) Q₂ × (has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N) ≃ has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N × has_bounded_valuation_representation (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := siegel_uniformization_1.comp (uniform_pair_iff.2 ⟨h_loc_10340, hBX, hV⟩) (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
    rw [hD]
    exact h
  have hres : (fun o => scale_valuation_representation (𝓔 := 𝓔) (N := N) 1
      (fun α : NormalizedWeightCoordinates κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => scale_valuation_representation 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := OppositeUnipotentFactorization.siegel_projection_bound w.A hU ι
    (a := (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite P).Y (exi_114 B X))
    (a₂ := (FiniteIndexData.exi_108 (fun p : has_bounded_valuation_representation (κ := κ) Q₂ × EquivariantDomainMap 𝓔 N => scale_valuation_representation 1 p.1 p.2) padic_coefficient_condition_of_finite P₂).Y (exi_114 V X))
    ((FiniteIndexData.exi_108 _ padic_coefficient_condition_of_finite P).mean _ hBX) ((FiniteIndexData.exi_108 _ padic_coefficient_condition_of_finite P).fix _ hBX)
    ((FiniteIndexData.exi_108 _ padic_coefficient_condition_of_finite P₂).mean _ h_loc_22007)
    (by rw [h_loc_3782]; exact (FiniteIndexData.exi_108 _ padic_coefficient_condition_of_finite P₂).fix _ h_loc_22007) hd' hip
  rw [h_loc_3782] at hs
  exact hs.2.1

theorem common_modulus_residue_estimate (hH : galois_field_measure_condition) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, valuation_range * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
      FiniteIndexData.SquareCornerBounds (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)
        (combine_invariant_families (N := N) 𝓔 fun α => (J' α).toEquivariantApproximation.toInv_100) (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  classical
  obtain ⟨C₁, c₁, h_loc_16239⟩ := PrimeMeasureBounds_4.exists_common_modulus_approximation_4 hH 3
  obtain ⟨C₂, c₂, h_arg_4230⟩ := PrimeMeasureBounds_4.exists_common_number_field_extension hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g h_le_4956 ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_21966 J Q' _ hQ' h_le_7962 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_8249 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_loc_3391 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.theta_pow_le_scale
  have h_loc_15201 : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.index_le_radius).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_le_121 : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ h_monic_37 B₀ hB₀
    have h := log_modulus_representation_bound Q₀ (fun i => (h_monic_37 i).trans h_loc_8249) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := h_arg_4230 C c hC₂ hc₂ w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact h_le_7962 i
      · rw [max_eq_left h]; exact h_loc_21966 i)
  obtain ⟨B, h_ne_zero_1238, hBX⟩ := exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q) hX.1
  have h_loc_17673 : siegel_uniformization_1 (exi_114 B X) := uniform_pair_iff.2 ⟨h_ne_zero_1238, hX, hBX⟩
  obtain ⟨B', h_loc_5448, h_arg_13447⟩ := exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q') h_loc_17673.1
  have h_loc_1695 : siegel_uniformization_1 (exi_114 B' (exi_114 B X)) := uniform_pair_iff.2 ⟨h_loc_5448, h_loc_17673, h_arg_13447⟩
  obtain ⟨V, h_loc_10340, h_ne_5⟩ := exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q₂) h_loc_1695.1
  have hB'X : Indep B' X := h_arg_13447.mono (FiniteMeasureModels.random_variable_relation_refl B') (FiniteMeasureModels.coordinate_pair_relation B X)
  have h_loc_9042 : siegel_uniformization_1 (exi_114 B' X) := uniform_pair_iff.2 ⟨h_loc_5448, hX, hB'X⟩
  have h_loc_6449 : Indep V (exi_114 B X) :=
    h_ne_5.mono (FiniteMeasureModels.random_variable_relation_refl V) (FiniteMeasureModels.coordinate_pair_relation B' (exi_114 B X))
  have h_loc_19550 : Indep V (exi_114 B' X) := h_ne_5.mono (FiniteMeasureModels.random_variable_relation_refl V) (fun ω ω' h => by
    simp only [exi_114, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := invariant_siegel_family_change_modulus (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 K) h_loc_17673 h_loc_10340 h_loc_6449
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (h_loc_16239 C c hC₁ hc₁ w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q hQ h_loc_21966 J B X h_loc_17673)
  have hs₂ := invariant_siegel_family_change_modulus (Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 K) h_loc_9042 h_loc_10340 h_loc_19550
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (h_loc_16239 C c hC₁ hc₁ w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q' hQ' h_le_7962 J' B' X h_loc_9042)
  rw [residue_family_of_weight_coordinates 𝓔 _ B X h_loc_17673, residue_family_of_weight_coordinates 𝓔 _ B' X h_loc_9042]
  refine (dist_triangle_right _ _ (filtration_level_condition_bounded_filtration_map X ((Inv_100.wei_100 K).Y (fun o => scale_valuation_representation 1 (V o) (X o)) ⊞₂
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (inv_cube_add_sqrt_le pol_110 (h_le_121 h_loc_21966 B h_ne_zero_1238.1))) (hs₂.trans (inv_cube_add_sqrt_le pol_110 (h_le_121 h_le_7962 B' h_loc_5448.1)))
    _ = 6 / sc.T := by ring
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := six_div_scale_le_error sc sc.hundred_le_thirtieth_power

end ExtendedRiemannHypothesis_1.Filter.ResidueSetMeasure
