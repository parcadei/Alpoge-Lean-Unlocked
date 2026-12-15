module
public import P.UniformScaleEstimate_M87392
public import P.DegreeCostLeIterate_M60904

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter
open ExtendedRiemannHypothesis_1.FiniteEventMeasure

private theorem invariant_pair_representation {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q)
    (hB : siegel_uniformization_1 B) (hΘ : 100 ≤ Θ) (h_le_675 : Θ ^ 40 ≤ sc.T) (h_loc_10017 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ))
    (size_le_theta_pow : ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.WeightedFiberEstimate ((Inv_100.smul ((5 * m : ℕ) : ℝ≥0)
        (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_7597 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_le_5806 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have h_le_6021 : ∀ α, siegel_uniformization_1 (fun o => B o α) := com_125.siegel_uniformization_coordinate_3 (X := fun α o => B o α) hB
  obtain ⟨h_arg_3650, hS1, hle_101, h_le_4055, he1, level_ne_one⟩ := degree_cost_le_iterate (K := ((1 : ℝ≥0) : ℝ)) hΘ h_le_675 hle_120 hN1 size_le_theta_pow
    (by simp) (by simpa using h_le_5806)
  have hP := polynomial_parameter_estimate (fun α : NormalizedWeightCoordinates κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω continuous_matrix_eq he₀ h_arg_3650 (fun α => (J α.2).mean _ (h_le_6021 α))
    (fun α => FlatUltrafilterModel.WeightedFiberEstimate.mono w ((J α.2).approx _ (h_le_6021 α)) le_rfl le_rfl he) (h_le_4055.trans hΛ)
  simp only [one_smul] at hP
  have h_loc_11658 := weighted_fiber_estimate_smul hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have h_le_4474 : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have hlo_121 : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ continuous_matrix_eq h
  have hS0 : 0 ≤ 2 * (((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w h_loc_11658 ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := hlo_121 3 10 (by norm_num)
  · have h_ne_zero_173 : 0 ≤ ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 hle_101 h_ne_zero_173 (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem quadratic_root_height_bound {ChainMatrixConditions : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.InvariantPairApproximation sc (Q i) a)
    (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (hB : siegel_uniformization_1 B)
    (hCf : ∀ (dou_100 : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R₀), (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) →
      1 ≤ R₀ →
      w.d.D ((FiniteIndexData.tra_117 zero_one_two_injective dou_100 R₀ hz).exi_107.exi_113 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (dou_100 v) + ChainMatrixConditions * (R₀ : ℝ) ^ 2)
    (h_ne_zero_1129 : 0 ≤ ChainMatrixConditions) (h_le_7672 : ChainMatrixConditions ≤ sc.G) (hΘ : 100 ≤ Θ) (h_le_675 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (h_loc_10017 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ))
    (size_le_theta_pow : ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (h_le_632 : sc.T ≤ ϖ) (h_loc_5993 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_loc_19021 : (R : ℝ) ≤ sc.G ^ 4) :
    w.WeightedFiberEstimate ((siegel_family_average ϖ R fun v => siegel_family_of_pair_approximations (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hne_106 : 0 < sc.G := by linarith
  have differential_eq : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h_arg_3122, hS2, hle_122, h_le_861, intertwine_transformed_operator, exc_100⟩ := degree_cost_le_iterate (K := ((m : ℝ≥0) : ℝ)) hΘ h_le_675 hle_120 hN1 size_le_theta_pow
    (by simpa using hm1) (by simpa using h_loc_10017)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := scaled_invariant_pair_bound (σ := NormalizedWeightCoordinates κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_arg_3122 (h_le_861.trans hΛ)
  have hinf := scaled_invariant_pair_bound (σ := NormalizedWeightCoordinates κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_arg_3122 (h_le_861.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set LieRepresentationData : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with h_le_4187
  set Gen_100 : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with h_loc_6066
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with pri_108
  have h_loc_11213 : ∀ v : marked_geometric_fiber, FiniteIndexData.cartier_image_condition (siegel_family_of_pair_approximations (κ := κ) J v) LieRepresentationData Gen_100 op := by
    intro v
    cases v with
    | none => exact FiniteIndexData.cartier_image_reindex (precomp_bijective_preserves_fiber_condition residue_map_bijective) hinf
    | some b => exact FiniteIndexData.cartier_image_reindex (precomp_bijective_preserves_fiber_condition (controlled_labelling_bijective b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have h_le_6326 : 0 ≤ LieRepresentationData := by positivity
  have h_le_6896 : 0 ≤ Gen_100 := by positivity
  have h_le_3769 : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, FiniteIndexData.cartier_image_condition (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i)))
      (4 * LieRepresentationData) (4 * Gen_100) (4 * op) := by
    intro i X hX
    have h := weighted_fiber_estimate_smul (h_loc_11213 (marked_fiber_triple i) X hX) (bounded_weighted_family_estimate (marked_fiber_triple i))
    have h_loc_8932 : ((bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [bounded_weighted_family_estimate, marked_fiber_triple] <;> norm_num
    exact FlatUltrafilterModel.WeightedFiberEstimate.mono w h (by gcongr) (by gcongr) (by gcongr)
  have h_loc_13257 : (1 : ℝ) ≤ ϖ := by linarith
  have h_loc_19816 : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast h_loc_13257
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_le_7799 : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [pri_108]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have pol_110 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have h_loc_23047 : (ϖ : ℝ) * (4 * LieRepresentationData + 4 * op) + 4 ≤ R := by
    have h1 : 4 * LieRepresentationData + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * LieRepresentationData = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [h_le_4187]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * LieRepresentationData + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 h_ne_zero_1094.le
    have e : (ϖ : ℝ) * (4 * LieRepresentationData + 4 * op + 4) = ϖ * (4 * LieRepresentationData + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨dou_100, hzI, h_arg_11973, h_loc_9617, -, h_loc_11649⟩ := FiniteIndexData.cartier_family_bound (k := 3) (by norm_num) zero_one_two_injective h_loc_19816
    (R₀ := R) (z := fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (siegel_family_of_pair_approximations (κ := κ) J (marked_fiber_triple i))) hz h_loc_23047 B hB
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := h_loc_11649 (1, 0) exists_ad_nilpotent_eigenvector_of_row_pairings B hB
  have complex_derivative_eq := weighted_fiber_estimate_smul hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le h_loc_13257 (by linarith)) h_loc_5993
    exact_mod_cast this
  have hlo_133 := hCf dou_100 R hzI h_arg_11973 hR1
  have h_le_2638 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w complex_derivative_eq ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) h_loc_13257
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) h_loc_13257
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    have integral_polynomial_hypothesis_of_aux_conditions : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have abv_100 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    rw [h_le_2638]
    linarith
  · have hsum : ∑ v, w.d.D (dou_100 v) ≤ 3 * (ϖ * (4 * Gen_100)) := by
      rw [Fin.sum_univ_three]
      linarith [h_loc_9617 0, h_loc_9617 1, h_loc_9617 2]
    have hlo_118 : (0 : ℝ) ≤ R := by positivity
    have h_le_389 : ChainMatrixConditions * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have h_loc_4634 : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ hlo_118 h_loc_19021 2
          _ = sc.G ^ 8 := by ring
      calc ChainMatrixConditions * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul h_le_7672 h_loc_4634 (by positivity) hne_106.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((FiniteIndexData.tra_117 zero_one_two_injective dou_100 R hzI).exi_107.exi_113
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((FiniteIndexData.tra_117 zero_one_two_injective dou_100 R hzI).exi_107.exi_113
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [h_le_2638]
      push_cast
      field_simp
    rw [e, div_le_iff₀ h_ne_zero_1094]
    have a1 : (ϖ : ℝ) * (4 * Gen_100) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1094.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) h_loc_13257
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have evr_100 : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have blm_100 : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have field_condition_of_matrix_valuation : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have frame_sub_ne_zero : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have def_100 : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have le_one_sub_inv_mul : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 h_ne_zero_1094.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have spe_100 : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) adj_101 h_le_632
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) adj_101.le
    rw [h_le_2638]
    linarith

theorem exists_uniform_radius_threshold : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.InvariantPairApproximation sc (Q i) a) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      w.WeightedFiberEstimate ((siegel_family_average ϖ R fun v => siegel_family_of_pair_approximations (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.WeightedFiberEstimate ((Inv_100.smul ((5 * m : ℕ) : ℝ≥0)
        (Inv_100.wei_100 fun α : NormalizedWeightCoordinates κ m => (J α.2).toEquivariantApproximation.toInv_100)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨ChainMatrixConditions, h_ne_zero_1129, hCf⟩ := exists_form_vanishing_on_translates_1
  refine ⟨40 + ⌈ChainMatrixConditions⌉₊, ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 κ m hm h_loc_10017 h_loc_6687 ϖ R h_le_632 h_loc_6679 h_loc_5993 h_loc_19021 Q _ hQ h_le_6758 a J B hB
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_675 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hne_106 : 0 < sc.G := by linarith
  have h_le_7597 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_le_5806 (by norm_num)
    linarith
  have h_le_7672 : ChainMatrixConditions ≤ sc.G := by
    have h1 : ChainMatrixConditions ≤ ((40 + ⌈ChainMatrixConditions⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil ChainMatrixConditions]
    have h2 : ((40 + ⌈ChainMatrixConditions⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈ChainMatrixConditions⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈ChainMatrixConditions⌉₊ < 100 ^ (40 + ⌈ChainMatrixConditions⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈ChainMatrixConditions⌉₊) ≤ Θ ^ (40 + ⌈ChainMatrixConditions⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := h_le_4956.log_terms_le_fractional_powers.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈ChainMatrixConditions⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_le_4956.bound_trans_eq
  have hcard : ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have size_le_theta_pow : ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_6021 : ∀ α, siegel_uniformization_1 (fun o => B o α) := com_125.siegel_uniformization_coordinate_3 (X := fun α o => B o α) hB
  exact ⟨quadratic_root_height_bound J B hB (hCf w) h_ne_zero_1129 h_le_7672 hΘ h_le_675 hm h_loc_10017 hN1 size_le_theta_pow he hΛ h_le_632 h_loc_5993 h_loc_19021,
    invariant_pair_representation J B hB hΘ h_le_675 h_loc_10017 hN1 size_le_theta_pow he hΛ⟩

end ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration
