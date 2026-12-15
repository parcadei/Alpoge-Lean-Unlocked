module

public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
public import P.FiniteMeasureScaleBounds_M81327
public import P.FiniteWeightedFiberBound_M01786
public import P.EntropyLeLogCardOfLoc_M03106
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.DistResidueMapLe_M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

private theorem coordinate_action_zero {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (hle_120 : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0) (hx : ∀ i, w.WeightedFiberEstimate (x i) G G e) :
    w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have hme_102 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ pol_110 (by omega)
  have h_le_20 : T ≤ G := hme_102.trans hle_120
  have hne_106 : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have h_loc_21431 : 0 < e₀ := by rw [he₀]; positivity
  have h_le_2209 : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [h_loc_22791]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [h_loc_22791]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_le_6888 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have exh_100 : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_loc_21431]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_bounded_prime_filtration (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.finite_weighted_fiber_bound Finset.univ (N := N) (by rw [h_loc_22791]; simp) (by rw [h_loc_22791]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => FlatUltrafilterModel.WeightedFiberEstimate.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) hne_106.le h_loc_21431 h_le_2209 (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w hsum (by linarith) ?_ ?_
  · have h_loc_18399 : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one adj_101]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem auxiliary_scale_bounds {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  unfold FiniteMeasureScaleBounds AdmissibleScale at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_1699) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))

private theorem invariant_pair_approximation_estimate_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Pl h_arg_11590 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (hle_120 : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X) :
    w.WeightedFiberEstimate ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (X o) := FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) X hX
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ α, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate u (X o) α :=
    ((joint_iff_marginals_and_independence (E := fun α o => e.finite_polynomial_system_estimate u (X o) α)).mp hY).1
  exact coordinate_action_zero (fun α => (J α).Y fun o => e.finite_polynomial_system_estimate u (X o) α) c₁ hT hle_120 hcard he
    (fun α => (J α).mean _ (co_mul_vec_eq_map_of_real_mul_vec α)) (fun α => (J α).approx _ (co_mul_vec_eq_map_of_real_mul_vec α))

private theorem prime_ultrascale_card_bound {sc : RationalUltrascale} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem exists_modular_scale_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      FiniteIndexData.cartier_image_condition (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h_arg_13318, he⟩ := auxiliary_scale_bounds hc hR hG
  have hle_120 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ pol_110 (by omega)).trans h_arg_13318
  have hG : 100 ≤ sc.G := (le_self_pow₀ pol_110 (by omega)).trans hle_120 |>.trans' hT
  have h := invariant_pair_approximation_estimate_1 e J u c₁ hT hle_120 (prime_ultrascale_card_bound hC.card_le) he X hX
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w h ?_ ?_ ?_
  · have differential_eq : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have h_le_3817 : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have abv_100 : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))

theorem exists_modular_family_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      FiniteIndexData.cartier_image_condition (FiniteMeasure_2.product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ HomogeneousPowerLift hC J u _ X hX
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_arg_13318, he⟩ := auxiliary_scale_bounds hc hR hG
  have hle_120 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ pol_110 (by omega)).trans h_arg_13318
  have h_le_3260 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ pol_110 (by omega)).trans h_arg_13318
  have h_loc_958 : sc.T ≤ sc.G := (le_self_pow₀ pol_110 (by omega)).trans h_le_3260
  have h_le_7418 : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ h_le_3260
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := prime_ultrascale_card_bound hC.card_le
  have hAdd : siegel_uniformization_1 fun o => combine_residue_families_1 (X o).1 (X o).2 := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec X hX
  have hA := invariant_pair_approximation_estimate_1 e J u c₁ hT hle_120 hcard he _ hAdd
  have hfst : siegel_uniformization_1 fun o => (X o).1 := FiniteIndexData.uniformization_comp_1 FiniteIndexData.fst_satisfies_prime_condition X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := com_125.entropy_le_log_card_of_loc hfst.1
    have h_le_1877 : (Fintype.card (ScaledFiltrationCompatibility.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.pointwise_pos α)
      simpa [nsmul_eq_mul] using this
    rw [h_le_1877, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have hne_106 : 0 < sc.G := by linarith
  have continuous_matrix_eq : 1 ≤ sc.G := by linarith
  have lift_compatibility_1 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := exists_bounded_prime_filtration (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : FiniteIndexData.FiniteResidueWeights_1.FiniteMeasureScaleBounds (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := FiniteIndexData.FiniteResidueWeights_1.scale_comparison hr hA (by nlinarith) (by
      have h_le_5742 : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_7418 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos hne_106 6])
    1 (by simpa using one_le_pow₀ continuous_matrix_eq) hfst.1 (σ := sc.T) pol_110 (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ continuous_matrix_eq) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have h_le_7296 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have hlo_200 : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) continuous_matrix_eq]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ continuous_matrix_eq) (by positivity)
    have differential_eq : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have h_le_7296 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hne_106).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_7418 7)
    have h_le_7145 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have spe_100 : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have finite_prime_condition_of_max_valuation_diff : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [finite_prime_condition_of_max_valuation_diff]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) h_arg_13318).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ pol_110 (by norm_num))
    have spe_100 : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le hne_106 (by linarith)
    have finite_prime_condition_of_max_valuation_diff : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le hne_106 (le_self_pow₀ continuous_matrix_eq (by norm_num))
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2
