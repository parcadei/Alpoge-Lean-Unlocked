module
public import P.SquareCornerBounds_M08298
import P.ExistsRatOfHeightBound_M64312
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.WeightedExceptionBound_M46911
import P.DistResidueMapLe_M30227
import P.PairingSingletonEqIntegral_M94734
import P.ExistsColumnChoiceForDetProduct_M70893
import P.PrimePowerLiftConditionReindex_M74183
import P.DistSumLeSumDist_M26422
import P.CardPiZmod_M77798

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

structure SeparatedScaleBounds (S S₁ δ : ℝ) : Prop where
  bound_refl : 100 ≤ S
  power_lower_bound : 10 ^ 9 ≤ S₁
  scale_condition_eq : S₁ ≤ S
  log_identity : S₁ ^ 8 ≤ S
  inv_scale_le : 1 / S₁ ≤ δ
  inv_le_one_1 : δ ≤ 1
  exists_bounded_degree_coefficients : ∃ ω : indexed_polynomial_family_parameter_condition, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem cartier_image_condition_mono {y : Inv_100 w Γ} {R R' D D' o o' : ℝ} (h : cartier_image_condition y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : cartier_image_condition y R' D' o' := by
  exact fun X hX => FlatUltrafilterModel.WeightedFiberEstimate.mono _ (h X hX) hR hD ho

theorem cartier_image_reindex {f : Γ' → Γ} (hf : padic_coefficient_condition f) {y : Inv_100 w Γ} {R D o : ℝ} (h : cartier_image_condition y R D o) :
    cartier_image_condition (exi_108 f hf y) R D o := by
  exact fun X hX => h _ (uniformization_comp_1 hf X hX)

theorem cartier_image_smul {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : Inv_100 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by have := hr.power_lower_bound; positivity) hr.inv_scale_le
  have exh_100 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  have abv_100 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.power_lower_bound]) 6) exh_100
  refine ⟨c • r, (IsRat.smul w.exists_bihomogeneous_coordinates hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [MetricCone.dist_smul_smul]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem entropy_bound_of_separated_scales {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : ∀ X : characteristic_locus → Γ, siegel_uniformization_1 X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : Inv_100 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (square_corner_bounds_map ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hδ1 := hr.inv_le_one_1
  have exh_100 : 0 < Real.log S := Real.log_pos (by linarith)
  have int_109 : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, module_condition_of_valuation_and_aut, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates int_109 hσ prime_bound_le hδ1 (hH X hX)
  have h_lt_505 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_6374 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ prime_bound_le]
    have : 1 ≤ S₁ * δ := by
      have h_le_5167 := hr.inv_scale_le
      rw [div_le_iff₀ (by linarith)] at h_le_5167
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prime_bound_le)).trans (by linarith)
  have h_le_1556 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  set RationalSymplecticTransport := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_515 : 0 ≤ RationalSymplecticTransport := by positivity
  have h_le_7914 : ρ * RationalSymplecticTransport ≤ 40 * S₁ ^ 4 := by
    have h1 : RationalSymplecticTransport ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * RationalSymplecticTransport ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 h_lt_515 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have h_loc_19218 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have polynomial_field_data : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have integral_polynomial_data_1 : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) h_loc_16387 4
  have h_le_8517 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have h_le_7875 : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.inv_scale_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h_loc_20888 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have h_le_3096 : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω polynomial_field_data hinv hδ1 (by linarith) (by nlinarith) h_le_3096
    (by nlinarith) h_loc_20888 hr' (IsRat.smul w.exists_bihomogeneous_coordinates hs ρ)
  have h_le_4605 : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [h_le_4605] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * RationalSymplecticTransport = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * RationalSymplecticTransport + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have level_ne_one : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h_lt_325 : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      h_loc_19218.trans (le_mul_of_one_le_right (by positivity) level_ne_one)
    have hB : 10 ^ 4 * (R + ρ * RationalSymplecticTransport + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have h_loc_19667 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have abv_100 : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have intermediate_field_matrix_2 := mul_le_mul_of_nonneg_right hC h_lt_325
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * RationalSymplecticTransport + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := MetricCone.dist_translate_scaled_sum r (ρ • s) (y.Y X) (ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o))
    rw [MetricCone.dist_smul_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left module_condition_of_valuation_and_aut h_lt_505
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o))
    nlinarith

theorem cartier_image_push [Nonempty Φ] {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) {y : Inv_100 w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) : cartier_image_condition (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := exists_independent_subset_rank_bound Φ hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hind.symm⟩
  rw [push_family_apply_1 y X U h_le_5808]
  obtain ⟨r, hr', hd⟩ := h _ h_le_5808
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  have hS := hr.bound_refl
  have hS₁ := hr.power_lower_bound
  have h_loc_16387 := hr.scale_condition_eq
  have ten_101 : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.power_lower_bound]) (by norm_num)) hr.log_identity
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hr.inv_scale_le
  have hδ1 := hr.inv_le_one_1
  have h_le_6691 : 1 ≤ S₁ * δ := by
    have h_le_5167 := hr.inv_scale_le
    rw [div_le_iff₀ (by linarith)] at h_le_5167
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have h_loc_6511 : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ prime_bound_le]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have lie_103 : 0 < N := Nat.succ_pos _
  have h_loc_24857 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_le_6503 : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_7064 : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) h_loc_16387) hr.inv_scale_le
  obtain ⟨u, hu, hud, -⟩ := rational_box_estimate w.exists_bihomogeneous_coordinates ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' lie_103 h_le_7064
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_loc_24857
  have h_le_4414 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast lie_103)
  have h_loc_10773 : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ h_le_4414]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have level_ne_one : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have h_loc_19003 : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul h_le_6503 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have abv_100 : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_19003 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) level_ne_one
    have := mul_le_mul_of_nonneg_right abv_100 level_ne_one
    nlinarith
  · have h1 := SiegelGeneratorStep.dist_filtration_map_le_2 X r (y.Y (exi_114 X U))
    have h2 := dist_triangle u (filtration_level_condition_bounded_filtration_map X r) (filtration_level_condition_bounded_filtration_map X (y.Y (exi_114 X U)))
    linarith

theorem invariant_family_error_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (h_loc_6297 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : Inv_100 w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (global_bound_of_projective_image θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : FiniteResidueWeights_1.FiniteMeasureScaleBounds S S₁ δ := ⟨hr.power_lower_bound, hr.log_identity,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.power_lower_bound]) (by linarith [hr.power_lower_bound])) hr.inv_scale_le, hr.inv_le_one_1, hr.exists_bounded_degree_coefficients⟩
  intro X hX
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by have := hr.power_lower_bound; positivity) hr.inv_scale_le
  have hS : 0 ≤ S := by linarith [hr.bound_refl]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.inv_scale_le
    rw [div_le_iff₀ (by linarith [hr.power_lower_bound])] at h
    rw [div_le_div_iff₀ (by linarith [hr.power_lower_bound]) (by norm_num)]
    linarith
  have hA := FiniteResidueWeights_1.bounded_parameter_smul_estimate hro hη (by linarith [hr.inv_le_one_1]) hX (y.fix X hX) θ hθ hσ h_loc_6297 hH (h X hX)
    (by linarith [hr.inv_le_one_1]) (by linarith)
  have h_le_7163 : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) prime_bound_le.le
  exact FlatUltrafilterModel.WeightedFiberEstimate.mono _ hA (by linarith [hr.inv_le_one_1]) le_rfl (by linarith)

theorem weighted_product_image_condition {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : Inv_100 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : cartier_image_condition y R D o) :
    cartier_image_condition (Inv_100.wei_100 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.exists_bounded_degree_coefficients
  exact FiniteListMeasure.finite_measure_family_estimate hr.bound_refl hr.power_lower_bound hr.scale_condition_eq hr.inv_scale_le hr.inv_le_one_1 ω hΛ hN hR hD h

end One

section arithmetic_scheme_data

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem single_modulus_family_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : Inv_100 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (exists_algebraically_closed_lift ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : FiniteResidueWeights_1.FiniteMeasureScaleBounds S S₁ δ := ⟨hr.power_lower_bound, hr.log_identity,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.power_lower_bound]) (by linarith [hr.power_lower_bound])) hr.inv_scale_le, hr.inv_le_one_1, hr.exists_bounded_degree_coefficients⟩
  exact FiniteResidueWeights_1.residue_measure_entropy_bound hro hr.inv_scale_le ρ hρ q' hσ h_loc_6297 hH hR hR' hD h

theorem product_modulus_family_bound {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : Inv_100 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : cartier_image_condition y R D o) :
    cartier_image_condition (square_corner_bounds_lift θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : FiniteResidueWeights_1.FiniteMeasureScaleBounds S S₁ δ := ⟨hr.power_lower_bound, hr.log_identity,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.power_lower_bound]) (by linarith [hr.power_lower_bound])) hr.inv_scale_le, hr.inv_le_one_1, hr.exists_bounded_degree_coefficients⟩
  exact FiniteResidueWeights_1.product_residue_measure_entropy_bound hro hr.inv_scale_le θ hθ q' hσ h_loc_6297 hH hR hR' hD h

end arithmetic_scheme_data

end FiniteIndexData

end ExtendedRiemannHypothesis_1
