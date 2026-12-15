module
public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.UniformPlaceEstimate_M71399
public import P.BoxIntegerShiftEstimate_M49546
public import P.UniformCoordinateEstimate_M86764
public import P.ValuationMatrixSqLeLogCard_M35476
public import P.EventuallyDistFiltrationLe_M60676
public import P.IntegralLeIntervalLengthMul_M49757
public import P.ExistsCountableCompatibleExtension_M89618
public import P.ArithmeticScaleBounds_M05571
public import P.ExistsIntegralCommutatorExpansion_M46468
public import P.FiberConstantEqSqrt_M11857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

set_option maxHeartbeats 800000 in
theorem relation_of_nonmembership (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : characteristic_locus → Box N), siegel_uniformization_1 Z →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, valuation_neighborhood_condition ℓ D.exi_107 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨tot_100, hC⟩ := large_scale_uniform_estimate hS 1
  obtain ⟨coordinate_field_const, hP⟩ := uniform_place_estimate_1 hS 1
  obtain ⟨pre_100, hI⟩ := uniform_place_family_bound hS 1
  obtain ⟨cF, hF⟩ := uniform_coordinate_estimate hS
  refine ⟨tot_100 + coordinate_field_const + pre_100 + cF + (cF + 2) + 300 * (100 * (coordinate_field_const + pre_100 + 1)) + 10, fun c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ h_loc_24771 hH h_mem_2083 J k ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 h_ne_zero_1223 σ' hσ1 h_loc_18522 h_arg_3638
    hΛ Z int_109 D h_loc_2606 h_le_487 hDz ℓ q => ?_⟩
  classical
  obtain ⟨h_loc_22210, h_loc_8098, h_mem_1528, h_le_1350, hn, h_loc_7557⟩ := ModularScaleBounds.ari_101 (by omega) hR hσ1 h_mem_2083 h_loc_24771 hΛ
  have h_loc_5443 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_loc_8098 hc') hG
  have h_loc_2002 : ∀ c' : ℕ, c' ≤ c → PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    ModularScaleBounds.endpoint_weight_estimate hc' h_loc_22210 h_loc_8098 h_mem_1528 h_loc_4613
  have h_le_8075 : ∀ c' : ℕ, c' ≤ c → FiniteMeasureScaleBounds c' sc g := fun c' hc' => FiniteMeasureScaleBounds.mono hc' hR
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) prime_measure_eq_4)
  have h_loc_20561 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_loc_6586 (by norm_num)
  have hle_130 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_loc_6586 h_loc_18522)
  have hlt_200 : 0 ≤ hi := le_trans hle_130.le hlh
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have hle_101 : (1 : ℝ) ≤ H := h_loc_4613.one_le_height_3
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (coordinate_field_const + pre_100 + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have h_le_1093 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_loc_21889 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_loc_9685 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg h_le_3767 _
  have hKP : 16 * (coordinate_field_const : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg pre_100 : (0 : ℝ) ≤ pre_100)]
  have hKI : 16 * (pre_100 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg coordinate_field_const : (0 : ℝ) ≤ coordinate_field_const)]
  have h_loc_15415 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg coordinate_field_const : (0 : ℝ) ≤ coordinate_field_const),
    (Nat.cast_nonneg pre_100 : (0 : ℝ) ≤ pre_100)]
  have h_loc_15005 : RealBlockBounds.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log PrimeToLevelData / PrimeToLevelData))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨val_151, h_loc_6586, h_loc_20561, hM1, h_le_1350, h_loc_22210, h_le_1093, hle_130, hlh, h_arg_3638, Real.sqrt_nonneg _, h_loc_15415⟩
  obtain ⟨err, h_arg_13539⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      RealBlockBounds.exists_integral_commutator_expansion k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log PrimeToLevelData / PrimeToLevelData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have h_lt_888 := RealBlockBounds.commutator_expansion_nonneg h_loc_15005
  have h_loc_20242 : 0 ≤ err := by
    rw [h_arg_13539]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) h_lt_888
  obtain ⟨hS0, hSn⟩ := stage_measure_bounds sc.n st hle_130 hsupp h_loc_23988 h_loc_4613.le_one
  have h_loc_9853 : stage_measure_bound sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have h_le_5396 : -(Fintype.card σ * Θ * hi) ≤ aggregate_weight e sc.n st := by
    have h1 := aggregate_weight_lower_bound e sc.n st hle_130 hlt_200 hsupp h_loc_4613.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) hlt_200
    linarith
  obtain ⟨h_arg_4482, h_loc_24866, h_loc_12456⟩ := family_integral_decomposition e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have h_loc_22557 : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have h_loc_12806 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 ≤ stage_measure_bound sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC tot_100 le_rfl w sc g (h_le_8075 tot_100 (by omega)) (h_loc_5443 tot_100 (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 tot_100 (by omega)) J u hu).2.1 Z int_109
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := exists_filtered_nilpotent_generators int_109
  have htop : B₀.top w.A.toNormalizedMeasureAction = witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z := hB₀.top
  have h_loc_1709 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := h_loc_4613.hundred_le_Q α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
    have lie_103 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log lie_103 (le_trans (le_mul_of_one_le_right lie_103.le h2) h1)
  have hlc : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box N)) ≤ Fintype.card σ * Θ :=
    ModularScaleBounds.log_card_box_le_sq N fun α => (h_loc_1709 α).trans (hQ α)
  have h_le_1686 : Real.log (Fintype.card (ScaledFiltrationCompatibility.Box N)) ≤ sc.T ^ 2 := by
    have h1 := ModularScaleBounds.log_card_box_le_sq (Θ := sc.T / 100) N fun α => (h_loc_1709 α).trans (h_loc_4613.pointwise_pos α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans h_loc_4613.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have h_le_368 : isi_100 (B₀.top w.A.toNormalizedMeasureAction) ^ 2 ≤ Real.log (Fintype.card (ScaledFiltrationCompatibility.Box N)) := by
    have h := valuation_matrix_sq_le_log_card w B₀ Z hB₀ int_109 id
    rw [htop]; exact h
  have h_le_4591 : isi_100 (B₀.exi_106 w.A.toNormalizedMeasureAction) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [top_integral_eq]; exact h_le_368.trans hlc
  have h_le_8040 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (valuation_matrix_sq_le_log_card w B₀ Z hB₀ int_109 (fun b x => b (residue_coordinate_index e x))).trans hlc
  have h_loc_12634 : ∀ v : ℤ, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (valuation_matrix_sq_le_log_card w B₀ Z hB₀ int_109 (fun b π => e.finite_polynomial_system_estimate v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := eventually_dist_filtration_le w (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z))
  obtain ⟨R₂, hR₂⟩ := eventually_dist_filtration_le w (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, h_loc_19996⟩ := eventually_dist_filtration_le w (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, h_loc_18331⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have h_loc_14963 : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)))
      (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact h_loc_19996 R (by omega)
  have h_loc_1705 : (weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [weighted_atlas_transform.projective_point_matrix, Matrix.det_fin_two]
  have h_loc_24098 : ∀ u, D.g u 0 0 * weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [h_loc_2606 u]; simp [weighted_atlas_transform.projective_point_matrix, gal_200]
  obtain ⟨h_loc_3007, hgi, hzi, h_integrable_31, h_loc_8979, h_loc_2755, h_mem_1243⟩ := exists_countable_compatible_extension D (weighted_atlas_transform.projective_point_matrix OnePoint.infty) h_loc_1705 h_loc_24098
    (weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z))) R (weighted_atlas_transform.bounded_integral_filtration_of_element R _)
  have ring_hom_ext_of_surjective_mod : ∀ v : Fin 2, ∃ D' : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = gal_200 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine exists_countable_compatible_extension D (gal_200 ((v : ℕ) : ℤ)) (by simp [gal_200, Matrix.det_fin_two]) ?_ _ R (weighted_atlas_transform.bounded_integral_filtration_of_element R _)
    intro u
    rw [h_loc_2606 u]
    have h0 := (h_ne_zero_1223 u).1
    have h1 := (h_ne_zero_1223 u).2
    fin_cases v <;> simp [gal_200] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose Isr_100 h_loc_6259 bounded_specialize_integer_variables h_loc_16840 hgl h_le_1280 h_loc_10868 using ring_hom_ext_of_surjective_mod
  have h_lt_370 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * isi_100 (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * stage_measure_bound sc.n st) + err := by
    intro u
    have uniform_point_valuation_bound := h_loc_12806 (ν u) (h_arg_2908 u)
    have hnz : isi_100 (D.z u) ≤ (σ' : ℝ) * isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := ModularScaleBounds.siz_101 w (D.z u) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z)
      rw [gauss_valuation_smul] at h1
      linarith [hDz u]
    rw [h_arg_13539]
    exact RealBlockBounds.scaled_square_error_le h_loc_15005 hS0 h_loc_9853 (matrix_norm_nonneg _) uniform_point_valuation_bound (matrix_norm_nonneg _) hnz
  have height_linear_forms_le := hF cF le_rfl w sc g (h_le_8075 cF (by omega)) (h_loc_5443 cF (by omega)) e st m l L q₀ N Q H (h_loc_2002 cF (by omega))
    lo hi hsupp h_loc_23988 hlh Θ hm hQ h_loc_24771 h_mem_2083 J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 (fun u => (h_ne_zero_1223 u).1) σ' hσ1 h_loc_18522 h_arg_3638
    (h_loc_7557 cF (by omega)) Z int_109 D h_loc_2606 h_le_487 hDz (0, 1) h_lt_370
  have hh : isi_100 (D.exi_107.exi_113 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * stage_measure_bound sc.n st) -
      2 * k * ((σ' : ℝ) * aggregate_weight e sc.n st) + err := by
    rw [h_arg_13539]; exact RealBlockBounds.quadratic_remainder_le h_loc_15005 h_loc_9685 h_loc_21889 height_linear_forms_le
  have hδ : 2 * isi_100 (D.exi_107.exi_113 (0, 1)) ≤ err := by
    rw [h_arg_13539]; exact RealBlockBounds.extension_matrix_error_bound h_loc_15005 hS0 h_loc_9853 h_le_5396 h_loc_9685 h_loc_21889 (matrix_norm_nonneg _) height_linear_forms_le
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * stage_measure_bound sc.n st) + 2 * k * hi * ((σ' : ℝ) * aggregate_statistic e sc.n st) - err ≤
      isi_100 (h_loc_3007.exi_107.exi_113 (0, 1)) ^ 2 := by
    have h_loc_20921 := hI pre_100 le_rfl w sc g (h_le_8075 pre_100 (by omega)) (h_loc_5443 pre_100 (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 pre_100 (by omega)) lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3638
      (h_loc_7557 pre_100 (by omega)) Z int_109 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (h_ne_zero_1223 u).1 h.symm)
      h_loc_3007 (fun u => (hgi u).trans (h_loc_2606 u)) (fun u => by rw [hzi u]; exact hDz u) h_loc_8979
      (by rw [h_loc_2755]; exact h_loc_14963.trans h_loc_22557)
    rw [pow_one, Int.cast_zero] at h_loc_20921
    have exists_bounded_lattice_generators_1 := ModularScaleBounds.local_test_square_lower_bound w (h_loc_3007.exi_107.exi_113 (0, 1))
      ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) 0 N).Y Z) (a := k * σ') (by positivity)
    have h_loc_20566 := RealBlockBounds.quadratic_constraint_bound h_loc_15005 pre_100 (Nat.cast_nonneg _) hKI (h_loc_12806 0 (by simp; linarith)) exists_bounded_lattice_generators_1 h_loc_20921
    rw [h_arg_13539]; linarith
  have hlo_102 : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ h_arg_2921 : weighted_atlas_transform.Data_1 w.A.M (k + 1),
      (∀ u : Fin k, h_arg_2921.g u.castSucc = D.g u) → (∀ u : Fin k, h_arg_2921.z u.castSucc = D.z u) →
      h_arg_2921.g (Fin.last k) = gal_200 v →
      dist (h_arg_2921.z (Fin.last k)) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * stage_measure_bound sc.n st) - 2 * k * ((σ' : ℝ) * aggregate_weight e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * family_scale_sum e sc.n st) - err ≤ isi_100 (h_arg_2921.exi_107.exi_113 (0, 1)) ^ 2 := by
    intro v s h_arg_8841 h_loc_10447 intermediate_field_valuation_condition_holds_3 h_arg_2921 mem_bot_of_is_algebraic bounded_integral_weighted_coeff h_loc_9168 h_lt_139
    have h_le_951 : ∀ u, s ≠ ν u := fun u h => by
      rcases h_loc_10447 with h0 | h0
      · exact (h_ne_zero_1223 u).1 (h.symm.trans h0)
      · exact (h_ne_zero_1223 u).2 (h.symm.trans h0)
    have h_lt_346 : ∀ u, ν u ≠ v := fun u h => by
      rcases h_arg_8841 with h0 | h0
      · exact (h_ne_zero_1223 u).1 (h.trans h0)
      · exact (h_ne_zero_1223 u).2 (h.trans h0)
    have h_le_8393 : (|s| : ℝ) ≤ H := by
      rcases h_loc_10447 with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have h_le_3264 := hP coordinate_field_const le_rfl w sc g (h_le_8075 coordinate_field_const (by omega)) (h_loc_5443 coordinate_field_const (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 coordinate_field_const (by omega)) lo hi hsupp h_loc_23988 hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hm hQ J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_arg_3638
      (h_loc_7557 coordinate_field_const (by omega)) Z int_109 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s h_le_8393 h_le_951 v h_arg_8841 h_lt_346 intermediate_field_valuation_condition_holds_3 h_arg_2921
      (fun u => (mem_bot_of_is_algebraic u).trans (h_loc_2606 u)) (fun u => by rw [bounded_integral_weighted_coeff u]; exact hDz u) h_loc_9168 (h_lt_139.trans h_loc_22557)
    rw [pow_one] at h_le_3264
    have exists_bounded_lattice_generators_1 := ModularScaleBounds.local_test_square_lower_bound w (h_arg_2921.exi_107.exi_113 ((s : ℚ), 1))
      ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) s N).Y Z) (a := k * σ') (by positivity)
    have h_loc_20566 := RealBlockBounds.quadratic_constraint_bound h_loc_15005 coordinate_field_const (Nat.cast_nonneg _) hKP (h_loc_12806 s h_le_8393) exists_bounded_lattice_generators_1
      (local_exponent_sum_sub_correction := -aggregate_weight e sc.n st + lo * family_scale_sum e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : isi_100 (h_arg_2921.exi_107.exi_113 ((s : ℚ), 1)) = isi_100 (h_arg_2921.exi_107.exi_113 (0, 1)) := by
      rw [h_arg_2921.exi_107.fib_105 hps, h_arg_2921.exi_107.fib_105 h_lt_370]
    rw [← hfeq, h_arg_13539]; linarith
  have wed_100 : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * stage_measure_bound sc.n st) - 2 * k * ((σ' : ℝ) * aggregate_weight e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * family_scale_sum e sc.n st) - err ≤ isi_100 ((Isr_100 v).exi_107.exi_113 (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact hlo_102 _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (Isr_100 0) (h_loc_6259 0) (bounded_specialize_integer_variables 0) (hgl 0)
        (by rw [h_le_1280 0]; exact hxd 0)
    · exact hlo_102 _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (Isr_100 1) (h_loc_6259 1) (bounded_specialize_integer_variables 1) (hgl 1)
        (by rw [h_le_1280 1]; exact hxd 1)
  have h_loc_1759 : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, weight_family_integral sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * isi_100 (B₀.exi_106 w.A.toNormalizedMeasureAction) ≤ matrix_family_bilinear_form (D.z u) (B₀.exi_106 w.A.toNormalizedMeasureAction) := by
    intro u
    have hc3 := (hC tot_100 le_rfl w sc g (h_le_8075 tot_100 (by omega)) (h_loc_5443 tot_100 (by omega)) e st m l L q₀ N Q H
      (h_loc_2002 tot_100 (by omega)) J (ν u) (h_arg_2908 u)).2.2.1 Z int_109 B₀ hB₀ (h_le_368.trans h_le_1686)
    rw [pow_one] at hc3
    have h1 := pairing_sub_profile_bound (B₀.exi_106 w.A.toNormalizedMeasureAction) (D.z u)
      (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : matrix_family_bilinear_form (B₀.exi_106 w.A.toNormalizedMeasureAction) (D.z u) = matrix_family_bilinear_form (D.z u) (B₀.exi_106 w.A.toNormalizedMeasureAction) := matrix_family_pairing_comm _ _
    have e2 : matrix_family_bilinear_form (B₀.exi_106 w.A.toNormalizedMeasureAction) (σ' • (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) =
        (σ' : ℝ) * matrix_family_bilinear_form ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y Z) (B₀.exi_106 w.A.toNormalizedMeasureAction) := by
      rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (matrix_norm_nonneg (B₀.exi_106 w.A.toNormalizedMeasureAction))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, weight_family_integral sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * isi_100 (B₀.exi_106 w.A.toNormalizedMeasureAction)) ≤ ∑ u, matrix_family_bilinear_form (D.z u) (B₀.exi_106 w.A.toNormalizedMeasureAction) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, weight_family_integral sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * isi_100 (B₀.exi_106 w.A.toNormalizedMeasureAction)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, weight_family_integral sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * isi_100 (B₀.exi_106 w.A.toNormalizedMeasureAction)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, matrix_family_bilinear_form (D.z u) (B₀.exi_106 w.A.toNormalizedMeasureAction) := Finset.sum_le_sum fun u _ => h_loc_1759 u
  have hb := RealBlockBounds.signed_sum_error_bound h_loc_15005 h_loc_12456 (by linarith) (matrix_norm_nonneg _) h_le_4591 hsum
  have hny : isi_100 (weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z))) ≤
      hi * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) + 2 := by
    have h1 := ModularScaleBounds.siz_101 w (weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)))
      (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z))
    rw [gauss_valuation_smul, Real.coe_toNNReal _ hlt_200] at h1
    linarith
  have h_loc_7254 := RealBlockBounds.square_le_weighted_product h_loc_15005 (matrix_norm_nonneg _) hny (matrix_norm_nonneg _) h_le_8040
  have hxn : ∀ v : Fin 2, isi_100 (weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := ModularScaleBounds.siz_101 w (weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z))
    rw [gauss_valuation_smul, Real.coe_toNNReal _ hle_130.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)))
    rw [h_arg_13539]
    exact RealBlockBounds.square_le_weighted_product h_loc_15005 (matrix_norm_nonneg _) (by linarith [hxd v]) (matrix_norm_nonneg _) (h_loc_12634 _)
  have h_loc_4727 : ∀ v : Fin 2, w.A.map_105 ℓ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ⊞₂
      w.A.map_105 ℓ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)) = w.A.map_105 ℓ (B₀.top w.A.toNormalizedMeasureAction) := by
    intro v; rw [htop]; exact box_integer_shift_estimate e ℓ ((v : ℕ) : ℤ) Z int_109
  have h_loc_12721 : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hlt_200, Real.coe_toNNReal _ hle_130.le, div_le_iff₀ hle_130]; linarith
  have nonnegative_scale_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200
  have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130.le
  have key := residue_data_extension ℓ (by omega) D h_loc_3007 Isr_100 hgi hzi h_integrable_31 h_loc_6259 bounded_specialize_integer_variables h_loc_16840 (Real.toNNReal_pos.mpr hle_130)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using h_loc_12721) (fun v : Fin 2 => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z))
    (residue_counterexample_sum_eq_zero w ℓ B₀) h_loc_4727 (le_max_right q (2 * R))
    (fun v : Fin 2 => weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e ((v : ℕ) : ℤ) Z)))
    (weighted_atlas_transform.bounded_integral_filtration_of_element R _) (fun v => weighted_atlas_transform.bounded_integral_filtration_of_element R _) h_loc_8979 h_loc_2755 h_mem_1243 hgl h_le_1280 h_loc_10868 h_loc_14963 hxd h_loc_20242 hz hh
    (by rw [nonnegative_scale_3]; exact hinf) (by intro v; rw [h_loc_9612]; exact wed_100 v) (by rw [nonnegative_scale_3, h_arg_13539]; linarith)
    (by rw [h_arg_13539]; exact h_loc_7254) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (coordinate_field_const + pre_100 + 1)) ≤ c := by linarith
  have habs := ModularScaleBounds.nat_mul_pow_le_pow (K := 300 * (100 * (coordinate_field_const + pre_100 + 1))) (a := cF + 2) (c := c) hcc h_le_1350
  push_cast at habs hK
  have h_loc_19016 : RealBlockBounds.exists_integral_commutator_expansion k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log PrimeToLevelData / PrimeToLevelData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * RealBlockBounds.exists_integral_commutator_expansion k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log PrimeToLevelData / PrimeToLevelData))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) h_lt_888
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * RealBlockBounds.exists_integral_commutator_expansion k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log PrimeToLevelData / PrimeToLevelData)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [h_arg_13539, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← h_loc_19016]
  calc ∑ v : ZMod ℓ, valuation_neighborhood_condition ℓ D.exi_107 v q ≤ ∑ v : ZMod ℓ, valuation_neighborhood_condition ℓ D.exi_107 v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => valuation_neighborhood_monotone ℓ D.exi_107 v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end ExtendedRiemannHypothesis_1.BlockNormalForm.LocalIntegration_1
