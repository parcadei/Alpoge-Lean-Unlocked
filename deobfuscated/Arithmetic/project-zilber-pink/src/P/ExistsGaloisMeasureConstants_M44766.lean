module
public import P.WeightedPlaceVector_M58418
public import P.GaloisFieldMeasureCondition_M09036
public import P.BoundedParameterFinsetSum_M46242
public import P.UniformFamilyWeightComparison_M13199
public import P.CardQuotientKerOfFrobeniusFixed_M75580
public import P.ScaledCountLeSixthPower_M40427
public import P.ScaledFamilyRankBound_M00998
public import P.CharacteristicFamilyPostcomp_M47067
public import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_galois_measure_constants (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      σ = 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      indexed_coordinate_lift w J X V U.lv.Adj_101 s p ≤ ultrascale_radius sc g iA Θ s p := by
  obtain ⟨h_arg_2484, hlo_156, hG⟩ := AdelicMeasure_5.galois_ball_family_estimate hH
  refine ⟨h_arg_2484, hlo_156, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨h_arg_6405, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨h_arg_14149, hN⟩ := AdelicMeasure_5.exists_uniform_scaled_measure_exponent (L := L) c₂ cF
  refine ⟨max (max h_arg_6405 h_arg_14149) 10, fun c hc => ?_⟩
  have hcg : h_arg_6405 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have uniform_point_valuation_bound : h_arg_14149 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_le_4032 : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.h_arg_7989
  have h_le_8034 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_6445 : isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ≤ sc.T ^ 3 := by
    have h2 := hN c uniform_point_valuation_bound w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) := matrix_norm_nonneg _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_8613 : sc.T ^ c ≤ g.β := hC.log_terms_le_fractional_powers.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ pol_110 h_le_4032) h_le_8613
  have h_ne_zero_1056 : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have polynomial_relation_iff : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have h_loc_2253 := (joint_iff_marginals_and_independence (E := fun α o => (X α o, V α o))).1 hC.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_20584 : ∀ α, siegel_uniformization_1 (X α) := fun α => siegel_uniformization_1.exists_level_three_translate (h_loc_2253.1 α)
  have h_loc_15161 : joint_observable_condition X := com_125.characteristic_family_postcomp h_loc_2253.2 (fun α (x : mem_of_coordinate_extension w.D (q α) × Θ α) => x.1)
  have hX : siegel_uniformization_1 fun o α => X α o := joint_iff_marginals_and_independence.2 ⟨h_loc_20584, h_loc_15161⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have h_loc_6822 : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨valuation_weight_1, h_arg_2836⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ valuation_weight_1 := fun α => h_arg_2836 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / valuation_weight_1 := ⟨_, rfl⟩
  have hst : s' = valuation_weight_1 • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : valuation_weight_1 = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have mem_base_of_mem_dvr_localizations : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have h_loc_11294 : (valuation_weight_1 : ℝ) ≤ g.β * sc.T := by
    have : valuation_weight_1 ≤ (g.β * sc.T).toNNReal :=
      h_arg_2836 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have h_loc_6021 := AdelicMeasure_5.scaled_measure_family_comparison w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC U p
  have height_linear_forms_le := AdelicMeasure_5.uniform_family_weight_comparison w p X hX (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) s' t valuation_weight_1 hst
  have h_loc_1676 := hG' c hcg w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hC hσ U p hp t mem_base_of_mem_dvr_localizations
  clear hG'
  have h_loc_5436 : weighted_residue_coordinate w p U.lv.normalization_eq Sum.inl t = exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X α)) t := by
    have hE : ∀ α, residue_coordinates p (U.lv.normalization_eq (Sum.inl α)) = residue_coordinates p (X α) := fun α => by rw [U.lv.left_inclusion_eq]; rfl
    unfold weighted_residue_coordinate
    exact congrArg (fun F => exists_iterate_close_to_constant (w.A.res p.1.P) F t) (funext hE)
  rw [h_loc_5436] at h_loc_1676
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    AdelicMeasure_5.card_quotient_ker_of_frobenius_fixed p fun a => by
      have := (hC.finite_place_sum_bound p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at h_loc_1676
  have h_mem_2130 : isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation ≤ sc.T ^ 3 := le_trans (Mri_100.size_le_of_bounded_filtration (Fin_101.weight_integral_eq_double_sum.trans w.W.mass) _) h_loc_6445
  have number_field_polynomial_4 : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [polynomial_relation_iff, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_1940 : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [polynomial_relation_iff]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt number_field_polynomial_4
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have h_loc_24171 : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := number_field_polynomial_4
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_6141 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
    linarith
  have h_le_6425 : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (valuation_weight_1 : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← h_loc_6822 α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ valuation_weight_1 := valuation_weight_1.2
  have hb : (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine height_linear_forms_le.trans ?_
    have hm : (valuation_weight_1 : ℝ) * matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X α)) t) ≤
        (valuation_weight_1 : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [h_loc_1676]
    have par_101 : (valuation_weight_1 : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul h_loc_11294 h_le_6141 h_le_6425 (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have h_loc_13658 : s' = fun α => (s α p).toNNReal := hs'
  rw [h_loc_13658] at hb
  have hR : ultrascale_radius sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [ultrascale_radius, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have h_le_8835 : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ pol_110) hβ) pol_110)
  have h_mem_588 : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have h_loc_18716 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have abv_100 : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have h_mem_1597 : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right abv_100 (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have combined_bound_eq : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [h_loc_6021, hb, h_loc_18716, h_mem_588]

end com_125.Field.Quantitative_1.subspace_bound_condition
