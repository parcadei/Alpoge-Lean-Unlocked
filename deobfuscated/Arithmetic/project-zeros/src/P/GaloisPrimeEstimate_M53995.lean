module

public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
public import P.MarkedEmbeddingCastSucc_M68495
public import P.HoldsOutsideSmallExceptionOfForall_M02478
public import P.ExistsPrimeMeasureThreshold_M92190
public import P.ExistsMeasureScaleThreshold_M38214
public import P.SevenLeScale_M02033
public import P.SumBiUnionLe_M33863
public import P.DistResidueMapLe_M30227
public import P.SiegelUniformizationCoordinate_M48199
public import P.EventuallyAvoidSmallDivisors_M72055
public import P.ScaleEstimateOfBounds_M64683

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_19
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2 com_125.PrimeResidues_8
set_option maxHeartbeats 800000 in
open Classical in
theorem galois_prime_estimate (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : weighted_atlas_transform.Data_1 w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B'))) ≤ δ →
      sc.ω.hol_101 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
          (∀ u, z (projective_residue_tuple P (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) u) = w.A.map_105 P (D.z u)) →
          k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st + lo * family_scale_sum e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹)) *
                  √(stage_measure_bound sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹))) ≤
            matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v))) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
              (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))) := by
  obtain ⟨extension_set_of_finset, hL⟩ := PrimeConeBlocks.exists_prime_measure_threshold_1 hS (c₁ + 1)
  obtain ⟨nat_matrix_to_real, hR⟩ := PrimeCountingMeasure_1.exists_prime_measure_threshold hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := IntegrableFunctions.exists_measure_scale_threshold_2 hS c₁
  obtain ⟨h_loc_11205, hU⟩ := IntegrableFunctions.large_scale_frame_bound
  refine ⟨extension_set_of_finset + nat_matrix_to_real + cN + h_loc_11205 + 20, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp hhi hlh
    PrimeToLevelData h_le_5412 weight_difference_bound Θ hΘ J k ν h_inj_91 prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 h_loc_19166 B' Z h_mem_481 s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D δ hδ hD h_loc_8654
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hle_120 := sc.cubic_splitting_bound
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le _)
  have congruent_one_pow : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ adj_101 (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have hgt_100 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have h_loc_3309 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := hgt_100.trans congruent_one_pow
  have hR' := h_loc_2635
  unfold FiniteMeasureScaleBounds AdmissibleScale at hR'
  obtain ⟨⟨-, -⟩, -, -, h_loc_22088, -, -, -, -, h_le_5311⟩ := hR'
  have h_ne_zero_1056 := g.beta_condition
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_le_1699 : 1 < g.β := by linarith
  have h_loc_22210 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_loc_19041 : (k : ℝ) ≤ sc.T := h_mem_1543.trans h_loc_22210
  have h_le_1908 : (Fintype.card σ : ℝ) ≤ sc.T := h_loc_4613.card_le.trans h_loc_22210
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_le_6533 : (0 : ℝ) ≤ σ' := σ'.2
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_1780 : (1 : ℝ) ≤ lo := le_trans h_loc_6586 h_loc_18522
  have hle_130 : (0 : ℝ) ≤ lo := by linarith
  have hlt_200 : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_loc_21112
  have h_loc_24386 : 0 ≤ X := mul_nonneg (mul_nonneg h_le_6533 (by linarith)) adj_101.le
  have h_loc_732 : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_loc_21112]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_loc_6586, hle_120, adj_101]) adj_101.le
    linarith only [this]
  have h_loc_1710 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_le_6533
    rw [h_loc_21112]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) adj_101.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_loc_732, pol_110]
  have h_le_4943 : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_loc_732 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_loc_1710 h1 (by positivity) h_loc_24386
      _ = X ^ 3 := by ring
  have hle_101 := h_loc_4613.one_le_height_3
  have hle_124 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.lambda_pos
  have residue_injective_outside_exception := BoundedResidueSums.fresh_integer_coordinate sc.ω ν h_inj_91 hle_101 h_arg_2908 s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3
  have h_ne_zero_973 : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((h_loc_4613.pointwise_pos α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J ν h_mem_1543 h_arg_2908 s h_le_8393 B' Z h_mem_481
  have hM2 := hR c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 PrimeToLevelData h_le_5412 weight_difference_bound (min Θ sc.T) h_ne_zero_973 B' Z h_mem_481 v wed_100
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 B' Z h_mem_481 v wed_100 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM1 hM2) residue_injective_outside_exception) ?_ ?_
  · linarith
  rintro P h_loc_14536 ⟨⟨m1, dot_product_singleton_words⟩, hinj, eva_108⟩
  refine ⟨hinj, eva_108, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_12612 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have h_le_62 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have h_loc_18716 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.lambda_le_scale_sq
    nlinarith only [h1, h2, h3, h4, h_loc_19166, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  have h_le_4907 := sc.tau_pos
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.ramification_index_pos
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le adj_101.le
    have h_loc_21736 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith [sc.linear_count_le_log_cube]
    exact sc.tau_eq_1.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have hlo_156 := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_loc_12612 _
    have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have tan_101 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left tan_101 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime (X := fun α o => combine_residue_families_1 (B' o) (Z o) α) hUX hm
  have h_loc_13119 : prime_power_residue_condition_1 sc.τ E (fun α => exists_uniform_adjoint_residual_bound fun o => combine_residue_families_1 (B' o) (Z o) α) := by
    refine ⟨h_loc_22855, fun α => (h_loc_18923 α).trans ?_⟩
    have tan_101 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ tan_101]
    exact hle α
  obtain ⟨hx, -, hy⟩ := m1 h_le_1176 E h_loc_13119
  obtain ⟨ev, exi_115, h_loc_6776⟩ := dot_product_singleton_words h_le_1176 E h_loc_13119
  rw [heq1] at h_loc_6776
  have hst : ∀ α, nonnegative_function_family_bound sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_4613.concatenate_intervals α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_loc_4613.depth hj)⟩
  have h_ne_zero_630 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ eva_108
    obtain ⟨i, -, hi'⟩ := h_loc_4613.supp α j μ eva_108
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi'
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad h_ne_zero_1056.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ eva_108).2]⟩
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_le_6454 : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_loc_4302 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have h_le_4595 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_bound_eq, h_le_6454, form_nonneg_of_mem]
  have h_le_7013 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_loc_19041 h_le_6533
    linarith only [this, h_loc_7430]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_loc_18716 _ (mul_nonneg (by positivity) hlt_200) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [h_le_4595, form_nonneg_of_mem]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_le_7013 hlt_200 (mul_nonneg (by positivity) (by linarith))
    have spe_100 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have finite_prime_condition_of_max_valuation_diff : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, spe_100, finite_prime_condition_of_max_valuation_diff, h5, h_le_4943, hT]
  have h_le_470 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, matrix_comparison_of_local_data, mul_nonneg (sq_nonneg (sc.n : ℝ)) matrix_comparison_of_local_data]
    have h2 := mul_le_mul_of_nonneg_right h1 hlt_200
    linarith
  have hsq : stage_measure_bound sc.n st ≤ Fintype.card σ * m :=
    IntegrableFunctions.short_support_estimate h_loc_4613.concatenate_intervals h_loc_4613.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_le_4108 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_loc_4613.depth) h_le_4595
  have h_loc_17881 : stage_measure_bound sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_le_1908 h_le_4108 (Nat.cast_nonneg _) adj_101.le
    nlinarith only [this, hsq]
  have h_loc_2990 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_4613.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_le_1908, adj_101, hT]
  have haN : √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_loc_17881, h_loc_2990, h_le_1908, pol_110])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have h_loc_11852 : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_loc_2990, pol_110])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) ≤
      √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [DenseRationalPlaceSystem.integrality_test_map_residue]
    rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_19962
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (exi_114 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z) = 0 := by
        show (FiniteIndexData.exi_108 (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec
            (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u))).Y (exi_114 B' Z) ⊞₂
            (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (exi_114 B' Z o).1) = 0
        rw [h1, valuation_matrix_const, MetricCone.smul_zero_1, box_zero_eq_top]
        show Inv_100.evaluate_siegel_family _ _ = 0
        simp [Inv_100.evaluate_siegel_family, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
      rw [h0]
      simp [isi_100]
    · have h := (hN c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J (ν u) (h_arg_2908 u) B' Z h_mem_481).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_loc_7254 : isi_100 (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)))) ≤
      √(stage_measure_bound sc.n st + Fintype.card σ) := by
    rw [DenseRationalPlaceSystem.integrality_test_map_residue]
    rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_19962
    · have h0 : (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)) = 0 := by
        show Inv_100.evaluate_siegel_family _ _ = 0
        simp [Inv_100.evaluate_siegel_family, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
      rw [h0]
      simp [isi_100]
    · have h := (hN c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J s h_le_8393 B' Z h_mem_481).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_le_3618 : isi_100 (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [DenseRationalPlaceSystem.integrality_test_map_residue]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J s h_le_8393 B' Z h_mem_481
    rcases wed_100 with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have h_ne_zero_1094 : 0 ≤ √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := Real.sqrt_nonneg _
  have h_le_2805 : √(10 * Real.log PrimeToLevelData / PrimeToLevelData) ≤ 4 := by
    have h_loc_16021 : (0 : ℝ) < PrimeToLevelData := by linarith
    have h1 : Real.log PrimeToLevelData ≤ PrimeToLevelData := (Real.log_le_sub_one_of_pos h_loc_16021).trans (by linarith)
    have h2 : 10 * Real.log PrimeToLevelData / PrimeToLevelData ≤ 4 ^ 2 := by
      rw [div_le_iff₀ h_loc_16021]; nlinarith
    calc √(10 * Real.log PrimeToLevelData / PrimeToLevelData) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h_le_5022 : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_le_1908, pol_110])
      _ = sc.T := Real.sqrt_sq adj_101.le
  have h_le_5109 : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_19962
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := h_loc_19962
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have h_le_5861 : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans h_loc_6776
  have h_loc_11159 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 h_ne_zero_1094
    linarith
  have h_loc_385 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) ≤ sc.T * 4 :=
      mul_le_mul h_le_5022 h_le_2805 h_ne_zero_1094 adj_101.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) h_ne_zero_1094)
    have a3 := mul_le_mul_of_nonneg_right a1 adj_101.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, h_loc_3309, pol_110]
  have h_loc_15676 : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y
      (exi_114 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (isi_100 (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction
      (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have h_loc_2605 : ∑ u, (isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y
        (exi_114 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y
          (exi_114 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) h_loc_3309
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h_loc_19041 (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [pol_110]
      linarith
    have polynomial_relation_iff : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have h_le_2154 : isi_100 (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [h_le_3618, h_loc_11852, h_loc_385, polynomial_relation_iff]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_le_4595, pol_110])
        _ = sc.T := Real.sqrt_sq adj_101.le
    exact BoundedResidueSums.scale_estimate_of_bounds hT h_le_6533 hle_130 (hlh.trans h_le_7013) hsn h_loc_2605 h_le_2154 h_le_4943 (Real.sqrt_nonneg _) h_loc_18716
  have hzx : ∀ u : Fin k, dist (z (projective_residue_tuple P (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) u.castSucc))
      (σ' • w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    exact (w.dist_residue_map_le_1 P _ _).trans (hD u)
  have hz₀ : dist (z (projective_residue_tuple P (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) (Fin.last k)))
      (lo.toNNReal • w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    exact (w.dist_residue_map_le_1 P _ _).trans h_loc_8654
  have key := PrimeMeasureEstimates_5.homogeneous_elimination_transform w e st sc.n hst h_loc_4613.energy_gap_le_perturbed_norm_sq h_loc_4613.le_one hsupp h_le_1780 hlh hhi h_ne_zero_630 P h_le_1176 h_le_470
    E h_loc_22855 prime_measure_eq_4 ν v hinj s (fun u h => eva_108 u h.symm) σ' hσ1 h_loc_18522
    (fun u => w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)))
    (w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B'))))
    (w.A.map_105 P ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))))
    (δ := δ) hx ⟨ev, exi_115, h_loc_6776⟩ hy z hzx hz₀ hp h_loc_15676
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have analytic_geometry : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg matrix_comparison_of_local_data h_le_6533) hε'0))
        (mul_nonneg hle_130 h_le_5861)
    refine (mul_le_mul_of_nonneg_left h_loc_7254 analytic_geometry).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hgt_100 (mul_nonneg matrix_comparison_of_local_data h_le_6533)
    have h2 := mul_le_mul_of_nonneg_left h_loc_11159 hle_130
    linarith
  · have hS : σ' * ∑ u, (isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y
        (exi_114 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (isi_100 (w.A.map_105 P ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y
          (exi_114 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) hgt_100
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 h_le_6533
      have e1 : (σ' : ℝ) * (k * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add h_le_3618 h_loc_11159) hle_130
    have hS0 : 0 ≤ k * (σ' * (√(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := mul_nonneg h_le_5109 h_ne_zero_1094
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg matrix_comparison_of_local_data (mul_nonneg h_le_6533 (by linarith))) (mul_nonneg hle_130 (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right hgt_100 hS0)
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_19
