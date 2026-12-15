module

public import P.PadicPointProximity_M70871
public import P.RationalScaleSumEstimate_M43166
public import P.BasisCardPos_M52681
public import P.ExistsAnnihilatorModPrincipal_M74048
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ExistsRatOfHeightBound_M88502
public import P.UniformBoundOfGeneratedAlgebra_M14995
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_test_smul_1 {w : FlatUltrafilterModel L} (g : residue_coordinate_space) (y : w.W.M.F) : isi_100 (g • y) = isi_100 y := by
  have h := bilinear_form_smul_invariant_1 g y y
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 h

theorem scaled_product_le_square {c RationalMatrixFamilyBounds S X M : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (h_lt_325 : 0 ≤ RationalMatrixFamilyBounds) (hL : RationalMatrixFamilyBounds ≤ 2 * S)
    (hX : X + 1 ≤ M) (hM : 0 ≤ M) : 10 * c * (X + 1) * RationalMatrixFamilyBounds ≤ 20 * S ^ 2 * M := by
  have h0 : 0 ≤ c * RationalMatrixFamilyBounds := mul_nonneg hc0 h_lt_325
  have h1 : c * RationalMatrixFamilyBounds ≤ S * (2 * S) := mul_le_mul hc hL h_lt_325 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h1 hM]

theorem log_scale_bounds {S : ℝ} (hS1 : 1 ≤ S) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ∧ 20 * S * (1 + Real.log (S / S⁻¹ ^ 14)) ≤ 320 * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have analytic_condition_12 : S / S⁻¹ ^ 14 = S ^ 15 := by
    rw [inv_pow, div_inv_eq_mul]; ring
  rw [analytic_condition_12, Real.log_pow]
  have h0 := Real.log_nonneg hS1
  have h1 := Real.log_le_sub_one_of_pos hS0
  push_cast
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left h1 hS0.le]

set_option maxHeartbeats 800000 in
theorem padic_proximity_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PadicPointProximity w ω y x e δ) (matrix_reindex_condition : FilteredNilpotentGenerators) (h_le_3745 : isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_loc_1054 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      PadicPointProximity w ω y' (fun P => ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) matrix_reindex_condition ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  obtain ⟨⟨hS, h_loc_22808, h_le_7296, hΛ⟩, hω, extension_size_le⟩ := hreg
  have h_le_7788 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_le_5340 : w.extension_set_of_finset ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans extension_size_le
  have h_le_8121 : (10 : ℝ) ^ 20 ≤ S := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_7788 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by linarith
  have h_loc_18401 : (0 : ℝ) ≤ ϱ := ϱ.2
  have continuous_matrix_eq : 1 ≤ G := (one_le_pow₀ hS1).trans h_loc_22808
  have root_relations : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_496 : 1 ≤ S ^ 7 := one_le_pow₀ hS1
  have h_le_2729 : 20000 * S ^ 9 ≤ G := by
    have h1 : S ^ 50 = S ^ 9 * S ^ 41 := by ring
    have h2 : 20000 ≤ S ^ 41 := (by linarith : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have h3 : 0 ≤ S ^ 9 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have h_lt_20 : S ^ 7 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_6638 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_1462 : Real.log (2 * G) ≤ 2 * S := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_le_7307 : 0 ≤ Real.log (2 * G) := Real.log_nonneg (by linarith)
  have htop : isi_100 (matrix_reindex_condition.top w.W) ≤ S := (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) hS0.le two_ne_zero).1 h_le_3745
  have h_loc_17884 : isi_100 (witt_lift_matrix_condition w.W (fin_110 matrix_reindex_condition.I)) ≤ S := by
    rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := w.W) matrix_reindex_condition, integral_test_smul_1] at htop
    exact htop
  have h_loc_19710 : isi_100 (finite_coordinate_element w.W matrix_reindex_condition.I) ≤ S := by
    rw [(norm_pairing_dist_of_sum_eq_zero (finite_coordinate_compatible_pair (W := w.W) matrix_reindex_condition.I)).1]
    exact h_loc_17884
  have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 ≤ S⁻¹ := by positivity
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_lt_332 : S⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have h_lt_714 : 0 < S⁻¹ ^ 14 := by positivity
  have h_le_7132 : S⁻¹ ^ 14 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_loc_4611 : S * S⁻¹ ^ 14 = S⁻¹ ^ 13 := by
    calc S * S⁻¹ ^ 14 = S⁻¹ ^ 13 * (S * S⁻¹) := by ring
      _ = S⁻¹ ^ 13 := by rw [hu, mul_one]
  have h_le_5063 : S⁻¹ ^ 13 ≤ 1 := pow_le_one₀ hu0 hu1
  have h_le_3036 : 1 / (2 * G) ≤ S⁻¹ ^ 13 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : S ^ 13 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_le_3212 : 4 * S⁻¹ ^ 13 ≤ S⁻¹ ^ 12 := by
    have : S⁻¹ ^ 13 = S⁻¹ ^ 12 * S⁻¹ := pow_succ _ _
    rw [this]
    have := mul_le_mul_of_nonneg_left h_lt_332 (pow_nonneg hu0 12)
    linarith
  obtain ⟨h_le_6326, h_le_4187⟩ := log_scale_bounds hS1
  have h_loc_566 : (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) ≤ 320 * S ^ 3 := by
    have := mul_le_mul h_loc_1054 h_le_4187 h_le_6326 hS0.le
    have e : S * (320 * S ^ 2) = 320 * S ^ 3 := by ring
    linarith
  have h_le_4338 : 0 ≤ (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) := mul_nonneg h_loc_18401 h_le_6326
  have h_loc_19980 : w.extension_set_of_finset * (S + 1) ≤ 2 * S ^ 2 := by
    have := mul_le_mul h_le_5340 (by linarith : S + 1 ≤ 2 * S) (by linarith) hS0.le
    have e : S * (2 * S) = 2 * S ^ 2 := by ring
    linarith
  have h_loc_11701 : (ϱ : ℝ) * (w.extension_set_of_finset * (S + 1)) ≤ 2 * S ^ 3 := by
    have := mul_le_mul h_loc_1054 h_loc_19980 (by positivity) hS0.le
    have e : S * (2 * S ^ 2) = 2 * S ^ 3 := by ring
    linarith
  have h_le_2695 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_loc_22808
  have h_le_2756 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
  have integral_polynomial_data_1 : 1000 * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 3)
    have e : S * S ^ 3 = S ^ 4 := by ring
    linarith
  obtain ⟨t0, h_arg_10472, -, h_arg_5715⟩ := com_125.Field.Quantitative_1.exists_rat_approx_of_uniform_box_bounds w (eventual_residue_model_of_local (FiniteMeasureModels.loc_finite_coordinate_projection matrix_reindex_condition.I)) hS1 h_lt_714 h_le_7132 h_loc_17884
  obtain ⟨n0, h_arg_7881, -, h_arg_6054⟩ := com_125.Field.Quantitative_1.exists_rat_approximation w matrix_reindex_condition.I hS1 h_lt_714 h_le_7132 h_loc_19710
  have ht := (FlatUltrafilterModel.IsRat.g w h_arg_10472 matrix_reindex_condition.g).smul ϱ
  have hn := (FlatUltrafilterModel.IsRat.g w h_arg_7881 matrix_reindex_condition.g).smul ϱ
  have h_le_8310 : w.extension_set_of_finset ≤ 2 * G := by linarith
  have h_le_861 : (2 * G) ^ 10 ≤ ω.Λ := by
    have h1 : 2 * G ≤ G ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by linarith : (0 : ℝ) ≤ G)
      rw [pow_two]; exact this
    have h2 : (2 * G) ^ 10 ≤ (G ^ 2) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
    have h3 : (G ^ 2) ^ 10 ≤ G ^ 1000 := by rw [← pow_mul]; exact pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    linarith
  have h_loc_18083 : (100 : ℝ) ≤ 2 * G := by linarith
  obtain ⟨v1, h_loc_15239, -, h_arg_2329⟩ := com_125.Field.Quantitative_1.uniform_bound_of_generated_algebra w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_loc_18083 h_le_8310 h_le_3036 h_le_5063
    (by linarith) (by linarith) (by linarith) (by linarith) h_le_861 hy ht
  have hX1 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 322 * S ^ 7 := by linarith
  have hle_101 := scaled_product_le_square h_loc_15926 h_le_5340 h_le_7307 h_le_1462 hX1 (by positivity)
  have e1 : 20 * S ^ 2 * (322 * S ^ 7) = 6440 * S ^ 9 := by ring
  obtain ⟨v2, h_arg_696, -, h_arg_4716⟩ := com_125.Field.Quantitative_1.uniform_bound_of_generated_algebra w ω hω (S := 2 * G) (δ := S⁻¹ ^ 13) h_loc_18083 h_le_8310 h_le_3036 h_le_5063
    (by linarith) (by linarith) (by linarith) (by linarith) h_le_861 h_loc_15239 hn
  have hX2 : R + (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + S⁻¹ ^ 13 +
      (ϱ : ℝ) * (20 * S * (1 + Real.log (S / S⁻¹ ^ 14))) + 1 ≤ 643 * S ^ 7 := by linarith
  have hle_122 := scaled_product_le_square h_loc_15926 h_le_5340 h_le_7307 h_le_1462 hX2 (by positivity)
  have e2 : 20 * S ^ 2 * (643 * S ^ 7) = 12860 * S ^ 9 := by ring
  refine ⟨v2, h_arg_696.mono ?_ ?_, ?_⟩
  · linarith
  · have h_le_6153 : S ^ 30 = S ^ 9 * S ^ 21 := by ring
    have h21 : 20000 ≤ S ^ 21 := (by linarith     : (20000 : ℝ) ≤ S).trans (le_self_pow₀ hS1 (by norm_num))
    have := mul_le_mul_of_nonneg_left h21 (by     positivity : (0 : ℝ) ≤ S ^ 9)
    linarith
  · obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := h
    refine ⟨g, hg0, has_independent_restrictions, ?_⟩
    have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω hm (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_arg_2329 h_arg_4716)
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω szp_100 (by have := pow_nonneg hu0 13; linarith) fun P hP hQ => ?_
    obtain ⟨h_ne_zero_368, ⟨h_loc_3705, -⟩, ⟨h_le_3344, -⟩⟩ := hQ
    have hPs : P ∈ w.GermExpressionBound := hω (Finset.mem_coe.2 hP)
    have exists_log_height_bound_of_monic : w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • t0)) = ϱ • (matrix_reindex_condition.g • w.dist_le_of_rare_residue_error P t0) := by
      rw [w.residue_algebra_map_mul P ϱ, w.residue_projection_smul_1 hPs matrix_reindex_condition.g t0]
    have hrn : w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • n0)) = ϱ • (matrix_reindex_condition.g • w.dist_le_of_rare_residue_error P n0) := by
      rw [w.residue_algebra_map_mul P ϱ, w.residue_projection_smul_1 hPs matrix_reindex_condition.g n0]
    have dt : dist (w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • t0))) (ϱ • matrix_reindex_condition.top (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [exists_log_height_bound_of_monic, FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := w.A.res P) matrix_reindex_condition, MetricCone.dist_smul_smul, _root_.dist_smul]
      have := mul_le_mul h_loc_1054 (show dist (w.dist_le_of_rare_residue_error P t0) (witt_lift_matrix_condition (w.A.res P) (fin_110 matrix_reindex_condition.I)) ≤ S⁻¹ ^ 14 from h_arg_5715 P hPs)
        dist_nonneg hS0.le
      linarith
    have exi_145 : dist (w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • n0))) (ϱ • matrix_reindex_condition.exi_106 (w.A.res P)) ≤ S⁻¹ ^ 13 := by
      rw [hrn, FilteredNilpotentGenerators.exi_106, MetricCone.dist_smul_smul, _root_.dist_smul]
      have := mul_le_mul h_loc_1054 (h_arg_6054 P hPs) dist_nonneg hS0.le
      linarith
    show dist (w.dist_le_of_rare_residue_error P v2) ((x P ⊞₂ ϱ • matrix_reindex_condition.top (w.A.res P)) ⊞₂ ϱ • matrix_reindex_condition.exi_106 (w.A.res P)) ≤ g P + (δ + S⁻¹ ^ 12)
    have e1 := dist_triangle (w.dist_le_of_rare_residue_error P v2) (w.dist_le_of_rare_residue_error P v1 ⊞₂ w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • n0)))
      ((x P ⊞₂ ϱ • matrix_reindex_condition.top (w.A.res P)) ⊞₂ ϱ • matrix_reindex_condition.exi_106 (w.A.res P))
    have e2 := dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P v1) (w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • n0))) (x P ⊞₂ ϱ • matrix_reindex_condition.top (w.A.res P))
      (ϱ • matrix_reindex_condition.exi_106 (w.A.res P))
    have spe_100 := dist_triangle (w.dist_le_of_rare_residue_error P v1) (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • t0))) (x P ⊞₂ ϱ • matrix_reindex_condition.top (w.A.res P))
    have finite_prime_condition_of_max_valuation_diff := dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P (ϱ • (matrix_reindex_condition.g • t0))) (x P) (ϱ • matrix_reindex_condition.top (w.A.res P))
    linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
