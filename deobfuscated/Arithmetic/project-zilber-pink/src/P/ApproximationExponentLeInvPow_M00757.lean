module
public import P.GaloisFieldMeasureCondition_M09036
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.PeriodUniformization_M74610
public import P.ResidueFamilyCompatibility_M83297
public import P.ExistsGaloisScaleExponent_M14173
public import P.GaloisFamilyScaleBound_M13347
public import P.PrimeFamilyScaleBound_M69743
public import P.NonnegOfInvariantApproximation_M68529
public import P.WeightIntegralEqDoubleSum_M09873
public import P.ScaledEntropyErrorLeInvPow_M44968

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

private theorem galois_translate_neg_mul {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)
    (scaled_pair_sum : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : characteristic_locus → mem_of_coordinate_extension w.D q) (Y : characteristic_locus → mem_of_coordinate_extension w.D q') (π : 𝓞 L) :
    w.galois_translate scaled_pair_sum U (fun o => -(π * w.conjugate_integer_family scaled_pair_sum Y o)) =
      fun ω => U ω - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) q (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (Y ω)) := by
  funext ω j
  simp [translate_coordinates, basis_coordinates_mod, sub_eq_add_neg]

private theorem one_le_ultrascale_height (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  linarith [(sc.exists_computable_growth_exponent P hP).2]

private theorem scale_le_beta_mul_scale {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c sc g) : sc.T ≤ g.β * sc.T := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  nlinarith

private theorem scale_pow_le_of_exponent_le {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hR : FiniteMeasureScaleBounds c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_mem_2083 : 1 ≤ g.β * sc.T := pol_110.trans (scale_le_beta_mul_scale hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (one_le_ultrascale_height sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hcc) hY).trans hq

private theorem uniform_approximation_exponent_mono {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    exists_uniform_approximation_exponent x T ≤ exists_uniform_approximation_exponent y T := by
  unfold exists_uniform_approximation_exponent
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem bin_entropy_le_three_mul_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := bin_entropy_le_three_mul_rpow h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem approximation_exponent_le_inv_pow {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    exists_uniform_approximation_exponent τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_loc_11711 : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [h_loc_11711] at hτ
  have h_ne_zero_1243 : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_loc_1774 : u ^ 2 * T ≤ 1 / 60 := by
    have h_loc_4145 : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [h_loc_4145]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have h_loc_10850 : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := bin_entropy_le_three_mul_sqrt h0 hτ1
    linarith
  have coefficient_linear_map_3 : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold exists_uniform_approximation_exponent
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem galois_small_parameter_estimate {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (h_loc_3015 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have h_ne_zero_861 : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h_mem_1801 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have matrix_geometry_eq : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have h_le_1990 : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have abv_100 : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) abv_100
      _ = 1e-12 := by norm_num
  have det_eq_weight_two_minor : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left adj_101.le]; nlinarith
  have h_loc_22265 : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left adj_101.le]
    nlinarith [mul_le_mul_of_nonneg_left hz matrix_comparison_of_local_data, mul_le_mul_of_nonneg_right hk adj_101.le]
  have h_mem_2083 : 0 ≤ β * T := by positivity
  have h_le_1470 : 0 ≤ k * (β * T) := mul_nonneg matrix_comparison_of_local_data h_mem_2083
  have galois_compatibility_of_surjective_hom : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs matrix_comparison_of_local_data
  have h_loc_24074 : 0 ≤ k * s₀ := mul_nonneg matrix_comparison_of_local_data hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have combine_arithmetic_bounds : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul det_eq_weight_two_minor (by linarith) (by linarith) adj_101.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right h_mem_1801 (by positivity)
      nlinarith
    have h_loc_2407 : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul galois_compatibility_of_surjective_hom combine_arithmetic_bounds h_loc_2407 h_le_1470
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have combine_arithmetic_bounds : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul galois_compatibility_of_surjective_hom (by linarith) (by linarith) h_le_1470
    have complex_coordinates : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [complex_coordinates]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) matrix_comparison_of_local_data
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) h_loc_22265 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk h_mem_1801 he0 adj_101.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul galois_compatibility_of_surjective_hom a1 (by positivity) h_le_1470
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul galois_compatibility_of_surjective_hom (by linarith) (by linarith) h_le_1470
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have h_loc_19016 : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have abv_100 : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have h_loc_24817 : 0 ≤ k * β := mul_nonneg matrix_comparison_of_local_data hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left h_loc_19016 h_loc_24817
    _ = k * β / (2 * T) := by ring

theorem galois_ball_scale_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : galois_field_measure_condition L)
    (hS : galois_field_bound L) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (scaled_pair_sum : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : PadicComplexValuation L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (valuation_weight_1 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ valuation_weight_1) →
      0 ≤ valuation_weight_1 → valuation_weight_1 ≤ g.β * sc.T →
    ∀ (h_loc_1304 : σ → Type) [∀ α, Fintype (h_loc_1304 α)] [∀ α, Nonempty (h_loc_1304 α)] [∀ α, DecidableEq (h_loc_1304 α)],
      (∀ α, Real.log (Fintype.card (h_loc_1304 α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (characteristic_locus → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, siegel_uniformization_1 G → mem_polar_cone_1 (r G)) ∧
      ∀ (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (Rx : ∀ α, characteristic_locus → h_loc_1304 α) (G : characteristic_locus → Θ),
        siegel_uniformization_1 (exi_114 (exi_114 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.exists_alg_closed_valuation_extension p).b (w.invariant_approximation_element J X) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
              (s α).toNNReal • witt_lift_matrix_condition w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (X α) ω), optional_coordinate_row (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          isi_100 ((prime_power_fiber_scaling_finset_sum Finset.univ fun α => (s α).toNNReal • witt_lift_matrix_condition w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.conjugate_integer_family scaled_pair_sum (X α) ω), optional_coordinate_row (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * valuation_weight_1 * Real.sqrt (Fintype.card σ * z) ∧
          isi_100 (r G) ≤ 10 * valuation_weight_1 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, h_arg_787⟩ := exists_galois_scale_exponent L hS
  obtain ⟨cH, h_loc_16300⟩ := exists_galois_scale_bound L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR scaled_pair_sum σ _ _ hcard S hf hi h_arg_7052 q _ z hq hqz h_loc_16434 J Ω h_loc_5753 h_le_8036 h_loc_12415 p hP π h_loc_13310 uniformizer_ne_zero_1 h_loc_16457 h_arg_4293
    𝔫 h_loc_14661 h_arg_11354 h_arg_1217 s valuation_weight_1 hs h_mem_1607 h_loc_15991 hlo_103 h_loc_1304 _ _ _ h_loc_12225
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_1282 : w.ball_scale_condition cH sc g := FlatUltrafilterModel.ball_scale_condition.mono w (by omega) hR
  have hW : w.extension_set_of_finset ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.extension_set_of_finset ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have h_loc_3603 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans h_loc_16434
  have h_mem_18 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => scale_pow_le_of_exponent_le (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := h_loc_16300 w sc g h_loc_1282 scaled_pair_sum σ hcard S hf hi h_arg_7052 q h_mem_18 h_loc_3603 J p hP s hs
  set s₀ : ℝ≥0 := valuation_weight_1.toNNReal with h_arg_13415
  have h_loc_1725 : (s₀ : ℝ) = valuation_weight_1 := Real.coe_toNNReal _ h_loc_15991
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [h_loc_1725]; exact h_mem_1607 α
  have h_loc_25102 : (s₀ : ℝ) ≤ g.β * sc.T := by rw [h_loc_1725]; exact hlo_103
  have hspec := galois_family_polar_and_bounded ST s₀
  refine ⟨ST.invariant_pair_family, inferInstance, inferInstance, galois_family_element ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : siegel_uniformization_1 (exi_114 (exi_114 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2)),
      siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple))
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (w.weighted_approximation_family ST.MatrixParameterBounds (fun α => (s α).toNNReal)
            (fun α ω => U α ω - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple α ω))) ⊞₂
          w.weighted_approximation_family ST.local_section_transform (fun α => (s α).toNNReal) upper_half_plane_quadruple)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U upper_half_plane_quadruple hUY
    have h := h_arg_787 w sc g scaled_pair_sum S hi q J p s ST h_arg_7052 hf hP hcard hs π h_loc_13310 uniformizer_ne_zero_1 h_loc_16457 h_arg_4293 U upper_half_plane_quadruple hUY
    have e : (fun α => w.galois_translate scaled_pair_sum (U α) fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o)) =
        fun α ω => U α ω - basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (ST.exponents α) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) (upper_half_plane_quadruple α ω)) :=
      funext fun α => galois_translate_neg_mul w scaled_pair_sum (U α) (upper_half_plane_quadruple α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', h_mem_1269, hXe, h_loc_9143⟩ :=
    galois_family_scale_bound ST h_arg_7052 hf hP hcard hs hs₀ h_loc_25102 hqz h_loc_16434 hW π h_loc_13310 uniformizer_ne_zero_1 h_loc_16457 h_arg_4293 hη _ _ G hU'
  have h_loc_8045 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pol_110 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (h_arg_1217 α)
  have h_loc_5011 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := h_loc_12415 α
    have h2 := ST.modulus_le_scale_pow α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ pol_110 (by omega)
    have h_ne_zero_348 : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) h_ne_zero_348
    nlinarith
  have product_index_transfer := prime_family_scale_bound_1 ST hc h_arg_7052 hf hP hcard hs hs₀ h_loc_25102 hqz h_loc_16434 π h_loc_13310 uniformizer_ne_zero_1 h_loc_16457 h_arg_4293 𝔫 h_loc_14661 h_arg_11354 Ω h_loc_5753
    h_loc_8045 h_loc_5011 h_loc_12225 _ _ G Y₀ X'' h_mem_1269 hXe
  have hnorm := galois_approximation_family_bound_1 ST h_arg_7052 hf hP hcard hs hs₀ h_loc_25102 hqz h_loc_16434 𝔫 Ω h_loc_5753 h_loc_12225 _ _ G hU'
  refine ⟨?_, by rw [← h_loc_1725]; exact hnorm.1, by rw [← h_loc_1725]; exact hnorm.2⟩
  have h_loc_4271 : ∀ α, (S α).local_exponent_sum_sub_correction (hi α) (s α) (p.1.P : ℕ) = s α * (profile_comparison sc.n (S α).concatenate_intervals
      (rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold ValuativeRankOneBounds.local_exponent_sum_sub_correction
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.beta_condition (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.beta_condition (by linarith)) h1
      exact ContinuousFieldMeasure.interval_endpoint_difference_bound (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have h_loc_3015 : 0 ≤ paired_sum_scale ST := Real.sqrt_nonneg _
  have h_le_4455 : 0 ≤ ST.ultrascale.τ := ST.ultrascale.tau_pos.le
  have h_loc_11711 : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have h_le_5394 : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hΦ : paired_sum_scale ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold paired_sum_scale
    rw [ST.doubled_scale_spec.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc exists_uniform_approximation_exponent (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.ultrascale.τ) (2 * sc.T) ≤ exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          uniform_approximation_exponent_mono (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := approximation_exponent_le_inv_pow hT (by positivity) le_rfl
  have hF := approximation_exponent_le_inv_pow hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ exists_uniform_approximation_exponent (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have hlo_101 := galois_small_parameter_estimate hT g.beta_condition (Nat.cast_nonneg _) hcard h_loc_16434 s₀.2 h_loc_25102 ST.e'' h_loc_3015 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).local_exponent_sum_sub_correction (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (profile_comparison sc.n (S α).concatenate_intervals (rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        weight_family_integral sc.n (rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [h_loc_4271]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ product_index_transfer
  have key : ∀ (A B decode_assignment E2 indexed_polynomial_row finitary_prime_condition integral_polynomial_hypothesis R : ℝ), A - decode_assignment - E2 - indexed_polynomial_row ≤ B → decode_assignment + E2 + indexed_polynomial_row + finitary_prime_condition + integral_polynomial_hypothesis ≤ R →
      A - R ≤ B - finitary_prime_condition - integral_polynomial_hypothesis := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ h_loc_9143 hlo_101

end com_125.Field.Quantitative_1
