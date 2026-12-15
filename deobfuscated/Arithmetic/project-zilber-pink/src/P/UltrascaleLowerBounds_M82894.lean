module
public import P.RelativeDifferentialPointData_M26888
public import P.ExtendCoordinateFamily_M91243
public import P.SquareCornerBounds_M37104
public import P.GaloisNumberFieldCondition_M71675
public import P.ExistsPairedArithmeticData_M29117
public import P.Jump_M31852
public import P.HundredLeThirtiethPower_M05925
public import P.LogHouseLeScaleSq_M90974
public import P.DivLeExpDecay_M81199
public import P.AbsNormEqPowAndDegreeBounds_M16074
public import P.CardBasisEqFinrank_M72526

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FiniteMeasureBounds

theorem ultrascale_lower_bounds_1 {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (hc : 1 ≤ c) :
    100 ≤ measure_eq_2 ∧ 2 ≤ g.β ∧ 1 ≤ padic_place_weight p ∧ padic_place_weight p ≤ measure_eq_2 ∧ measure_eq_2⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.hundred_le_parameter
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have aev_102 : measure_eq_2 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ pol_110 (by norm_num)
  have h_loc_20578 : (1 : ℝ) ≤ sc.T := pol_110.trans aev_102
  have hβ : sc.T ^ c ≤ g.β := K.log_terms_le_fractional_powers.1.2.2.2.1
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ h_loc_20578 (by omega)
  have hP1 : (1 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : polynomial_size_2 p ≤ Fintype.card w.D := by
    have h1 := (abs_norm_eq_pow_and_degree_bounds p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.toMaskedCoefficientBounds.card_basis_eq_finrank
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.inv_sq_pos, g.scale_eq_4.trans (by norm_num)⟩
  calc padic_place_weight p = (place_index p : ℝ) ^ (polynomial_size_2 p - 1) := rfl
    _ ≤ (place_index p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ measure_eq_2 := K.sum_compl_coordinates_pow_nonneg

end FiniteMeasureBounds

theorem exists_large_galois_threshold (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_loc_10103 : K.galois_profile_condition Alg_100 a, (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * measure_eq_2 ^ 2 →
      K.RelativeDifferentialPointData (Alg_100 x) → K.RelativeDifferentialPointData (Alg_100 y) → (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.RelativeDifferentialPointData (Alg_100 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      galois_interval_comparison (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * padic_place_weight p →
      hi * padic_place_weight p ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X))
               (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 (pos α))
                 fun α => X (pos α))) ≤
        matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X))
          (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 _)
            fun α => X (Function.update pos α₀ y α))) + measure_eq_2 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := exists_large_valuation_threshold hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ h_le_6179
    h_loc_12016 hhi h_le_2334 h_loc_1176 h_loc_20575 pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_loc_2669 h_ne_79 h_arg_10030 h_loc_4268 hq
  obtain ⟨σ₀, _, _, h_arg_11094, _, _, h_arg_10458, _, _, N, _, h_loc_18711, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_loc_13017, h_mem_1119, h_le_7121, h_le_828,
    h_arg_191, h_loc_21110, h_loc_17977⟩ := hB c hc cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ
    h_le_6179 h_loc_12016 hhi h_le_2334 h_loc_1176 h_loc_20575 pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_loc_2669 h_ne_79 h_arg_10030 h_loc_4268 hq
  obtain ⟨h_loc_22210, h_loc_2926, h_loc_3705, h_loc_21966, h_loc_17807, hlt_103, h_le_3447⟩ := FiniteMeasureBounds.ultrascale_lower_bounds_1 K (by omega)
  have hle_130 : 0 ≤ lo := by linarith
  have h_loc_14674 : 2 ≤ hi := by linarith
  have adj_101 : 0 < measure_eq_2 := by linarith
  have h_ne_zero_368 : 0 ≤ padic_place_weight p := by linarith
  have hτ : S.E.integer_index_set.τ = S.D.integer_index_set.τ := h_mem_1119.trans h_loc_13017.symm
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ Real.exp g.η := Real.one_le_exp hlt_103.le
  have h_le_1085 : Real.exp g.η ≤ measure_eq_2 :=
    (Real.exp_le_exp.mpr h_le_3447).trans (by linarith [Real.exp_one_lt_d9])
  have h_le_3969 : measure_eq_2 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_ne_zero_1056 : 0 ≤ g.β := by linarith
  have h_le_6672 : padic_place_weight p * hi ≤ g.β * measure_eq_2 ^ 3 := by
    calc padic_place_weight p * hi ≤ measure_eq_2 * (g.β * measure_eq_2 ^ 2) := mul_le_mul h_loc_21966 hhi (by linarith) adj_101.le
      _ = g.β * measure_eq_2 ^ 3 := by ring
  set galois_integral_coordinate : ℝ≥0 := lo.toNNReal with h_arg_13745
  set HI : ℝ≥0 := (padic_place_weight p * hi).toNNReal with h_arg_4811
  have h_loc_20689 : (galois_integral_coordinate : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_mem_1325 : (HI : ℝ) = padic_place_weight p * hi := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_368 (by linarith))
  have h_le_2781 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_mem_1325, NNReal.coe_one]; nlinarith
  have h_loc_16257 : (galois_integral_coordinate : ℝ) ≤ g.β * S.measure_eq_2 ^ 2 := by rw [h_loc_20689, hT]; linarith
  have blo_104 := S.common_index_interval_bound hτ galois_integral_coordinate HI (by rw [h_loc_20689, h_le_7121]) h_loc_16257 h_le_2781
    (by rw [h_mem_1325, h_le_828]; exact le_mul_of_one_le_left (by linarith) h_loc_3705)
    (by rw [h_mem_1325]; exact h_le_6672.trans (mul_le_mul_of_nonneg_left h_le_3969 h_ne_zero_1056))
  have h_loc_18270 := S.jump_1 S.D.coordinate_derivation galois_integral_coordinate HI S.D.mem_span_variables_of_constant_coeff_zero S.D.measure_normalization_constant blo_104 (by rw [h_loc_20689]; exact h_le_6179) h_loc_16257 (by rw [h_loc_20689, h_arg_191])
    (by rw [h_loc_20689, h_loc_21110]; exact h_loc_12016.trans (le_mul_of_one_le_left (by linarith) parabolic_lie_automorphism_exp_of_nilpotent_ad)) h_le_2781
    (by rw [h_mem_1325, h_loc_17977, mul_comm]; exact h_loc_4268)
    (by rw [h_mem_1325]; exact h_le_6672.trans (mul_le_mul_of_nonneg_left h_le_3969 h_ne_zero_1056)) (by rw [h_mem_1325, hT]; exact h_le_6672)
    (by rw [h_mem_1325, h_loc_20689, hC, mul_comm (padic_place_weight p) hi]; exact_mod_cast hq)
  have hswap := S.separated_interval_estimate hτ (by rw [hT]; exact h_loc_17807) h_le_3447
    (by rw [h_le_828, h_loc_21110, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [h_loc_21110, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [h_loc_21110, hT]
      calc Real.exp g.η * hi ≤ measure_eq_2 * (g.β * measure_eq_2 ^ 2) := mul_le_mul h_le_1085 hhi (by linarith) adj_101.le
        _ = g.β * measure_eq_2 ^ 3 := by ring)
  have hcomm : matrix_family_bilinear_form S.D.coordinate_derivation S.E.coordinate_derivation = matrix_family_bilinear_form S.E.coordinate_derivation S.D.coordinate_derivation := by unfold MetricCone.matrix_family_bilinear_form; rw [dist_comm]; ring
  have h2 := two_mul_zpow_le (measure_eq_2 := measure_eq_2) (by linarith)
  have key : matrix_family_bilinear_form (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ matrix_family_bilinear_form (S.Φ S.D.c₀) (w.map_105 p S.u') + measure_eq_2 ^ (-30 : ℤ) := by
    rw [hT] at h_loc_18270 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem exists_uniform_galois_threshold_2 (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_loc_10103 : K.galois_profile_condition Alg_100 a, (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * measure_eq_2 ^ 2 →
      K.RelativeDifferentialPointData (Alg_100 x) → K.RelativeDifferentialPointData (Alg_100 y) → (Alg_100 y : ℝ) * K.Γ ≤ Alg_100 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.RelativeDifferentialPointData (Alg_100 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (scaled_ball_weight g (K.iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      galois_interval_comparison (g := g) a x y 1 lo hi → lo ≤ lo' → padic_place_weight p * hi ≤ (place_index p : ℝ) ^ polynomial_size_2 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * padic_place_weight p →
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X))
               (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 (pos α))
                 fun α => X (pos α))) ≤
        matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X))
          (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α)) (K.small_range_sequence_of_bounds fun α => h_loc_10103.2 _)
            fun α => X (Function.update pos α₀ y α))) + measure_eq_2 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := exists_large_ball_threshold hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ h_le_6179
    h_loc_12016 hhi h_le_2334 h_loc_1176 h_loc_20575 pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_loc_2669 h_ne_79 h_arg_7189 hq h_loc_4268
  obtain ⟨σ₀, _, _, h_arg_11094, _, _, h_arg_10458, _, _, N, _, h_loc_18711, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_loc_13017, h_mem_1119, h_le_7121, h_le_828,
    h_arg_191, h_loc_21110, h_loc_17977, hQ⟩ := hB c hc cF hcF w sc g measure_eq_2 σ p κ K ν Alg_100 a uniform_polynomial_criterion_bind Λ h_le_5231 h_loc_10103 hcard X hX exists_ad_nilpotent_eigenvector_of_row_pairings x y lo hi hxy hσ
    h_le_6179 h_loc_12016 hhi h_le_2334 h_loc_1176 h_loc_20575 pos hpos h_le_8100 α₀ hα₀ hy lo' hi' h_loc_2669 h_ne_79 h_arg_7189 hq h_loc_4268
  obtain ⟨h_loc_22210, h_loc_2926, h_loc_3705, h_loc_21966, h_loc_17807, hlt_103, h_le_3447⟩ := FiniteMeasureBounds.ultrascale_lower_bounds_1 K (by omega)
  have hle_130 : 0 ≤ lo := by linarith
  have h_le_3419 : 2 ≤ lo := by linarith
  have adj_101 : 0 < measure_eq_2 := by linarith
  have h_ne_zero_368 : 0 ≤ padic_place_weight p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlt_103.le)
  have h_loc_7207 : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.scale_eq_4]
  have h_le_3969 : measure_eq_2 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_ne_zero_1056 : 0 ≤ g.β := by linarith
  have h_le_6672 : padic_place_weight p * hi ≤ g.β * measure_eq_2 ^ 3 := by
    calc padic_place_weight p * hi ≤ measure_eq_2 * (g.β * measure_eq_2 ^ 2) := mul_le_mul h_loc_21966 hhi (by linarith) adj_101.le
      _ = g.β * measure_eq_2 ^ 3 := by ring
  set galois_integral_coordinate : ℝ≥0 := lo.toNNReal with h_arg_13745
  have h_loc_20689 : (galois_integral_coordinate : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_loc_16257 : (galois_integral_coordinate : ℝ) ≤ g.β * S.measure_eq_2 ^ 2 := by rw [h_loc_20689, hT]; linarith
  have blo_104 := S.frobenius_coordinate_bound h_loc_13017 hQ galois_integral_coordinate (by rw [h_loc_20689, h_le_7121]) h_loc_16257 (by rw [h_le_828]; linarith)
  rw [h_le_828] at blo_104
  set HI : ℝ≥0 := (padic_place_weight p * hi).toNNReal with h_arg_4811
  have h_mem_1325 : (HI : ℝ) = padic_place_weight p * hi := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_368 (by linarith))
  have h_le_2781 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_mem_1325, NNReal.coe_one]; nlinarith
  have h_loc_10794 : Real.exp (-g.η) * lo * padic_place_weight p ≤ padic_place_weight p * hi := by
    calc Real.exp (-g.η) * lo * padic_place_weight p ≤ 1 * hi * padic_place_weight p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem h_loc_12016 hle_130 zero_le_one) h_ne_zero_368
      _ = padic_place_weight p * hi := by ring
  have h_loc_18270 := S.jump_1 S.restricted_transcendental_parameter galois_integral_coordinate HI S.D.mem_span_variables_of_constant_coeff_zero S.D.measure_normalization_constant blo_104 (by rw [h_loc_20689]; exact h_le_6179) h_loc_16257 (by rw [h_loc_20689, h_arg_191])
    (by rw [h_loc_20689, h_loc_21110]; exact h_arg_7189) h_le_2781
    (by rw [h_mem_1325, h_loc_17977]; exact h_loc_4268.trans h_loc_10794)
    (by rw [h_mem_1325]; exact h_le_6672.trans (mul_le_mul_of_nonneg_left h_le_3969 h_ne_zero_1056)) (by rw [h_mem_1325, hT]; exact h_le_6672)
    (by rw [h_mem_1325, h_loc_20689, hC]; exact_mod_cast hq)
  have hswap := S.frobenius_interval_bound h_loc_13017 hQ (by rw [hT]; exact h_loc_17807) h_le_3447 (by rw [h_loc_17977, h_le_7121]; exact h_loc_4268)
    (by
      rw [h_le_7121]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 h_loc_3705)
    (by
      rw [h_le_7121, hT]
      calc Real.exp (-g.η) * lo * padic_place_weight p ≤ 1 * (g.β * measure_eq_2 ^ 2) * measure_eq_2 :=
            mul_le_mul (mul_le_mul hem (h_loc_12016.trans hhi) hle_130 zero_le_one) h_loc_21966 h_ne_zero_368 (by positivity)
        _ = g.β * measure_eq_2 ^ 3 := by ring)
  have hcomm : matrix_family_bilinear_form (w.map_105 p S.u') (S.Φ S.D.c₀) = matrix_family_bilinear_form (S.Φ S.D.c₀) (w.map_105 p S.u') := by
    unfold MetricCone.matrix_family_bilinear_form; rw [dist_comm]; ring
  have h2 := two_mul_zpow_le (measure_eq_2 := measure_eq_2) (by linarith)
  have key : matrix_family_bilinear_form (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ matrix_family_bilinear_form (S.Φ S.D.c₀) (w.map_105 p S.u') + measure_eq_2 ^ (-30 : ℤ) := by
    rw [hT] at h_loc_18270 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end com_125.Field.Quantitative_1.subspace_bound_condition
