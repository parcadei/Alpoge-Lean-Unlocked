module
public import P.GaloisScaleData_M64671
import P.ExistsNearbyBoundedPoint_M34549
import P.WeightedFiberEstimateOfEntropy_M11483
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.ResidueMapEqOfPrime_M34081
import P.ExistsMaximalIdealOfValuation_M25131
import P.HomogeneousFormBound_M62594
import P.PrimePowerBoundsEq_M87313
import P.HomogeneousSpanEqCoreRelation_M00286
import P.UniformFamilyIntegralBound_M08896
import P.EventuallyAndOfFieldExtensions_M51302
import P.ScaleRadius_M59346
import P.ExistsBranchedFibersAndPullback_M63367
import P.FinsetSumCharacterCongr_M50030
import P.FiltrationLevelConditionBoundedFiltrat_M52114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

private theorem residue_base_point (W : com_125.FlatUltrafilterModel) (P : Nat.Primes) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    (W.core P).exi_102 (matrix_reindex_condition.exi_106 (W.core P).W') = matrix_reindex_condition.exi_106 (W.A.res P) := by
  unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
  rw [Core.map_smul_residue]
  congr 1
  exact (W.core P).F _ (eventual_residue_model_top _)

private theorem prime_power_uniformity (W : com_125.FlatUltrafilterModel) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, nonnegative_function_family_bound n (a i))
    {E : ν → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o i => E i o) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    -(∑ i, Cone.paired_integrals_eq_diagonal P n (a i)) ≤ matrix_family_bilinear_form (W.homogeneous_mem_span_of_degree_gt P n a E) (matrix_reindex_condition.exi_106 (W.A.res P)) := by
  rw [W.homogeneous_span_eq_core_relation P h7, ← residue_base_point W P matrix_reindex_condition, ((W.core P).preserves_pairing_and_invariant _ _).1]
  exact Cone.homogeneous_form_bound (W.sys P h7) ha hE matrix_reindex_condition

private theorem uniform_row_transvection {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → characteristic_locus → ZMod m} (hE : siegel_uniformization_1 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    siegel_uniformization_1 fun o α => row_transvection E i j' s α o := by
  have h := Ari_102.number_field_zeta_condition.ResidueIntegration_1.siegel_uniformization_unit_shear hE hij (isUnit_one (M := ZMod m)) s
  simpa only [row_transvection, one_mul] using h

private theorem top_norm_eq {K : Type} [Field K] (W : NormalizedMeasureAction K) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    isi_100 (matrix_reindex_condition.exi_106 W) = isi_100 (matrix_reindex_condition.top W) := by
  have hnt : matrix_reindex_condition.exi_106 W ⊞₂ matrix_reindex_condition.top W = 0 := PrimeIndexedMeasures.boundary_add_top_eq_zero (W := W) matrix_reindex_condition
  have hsq : isi_100 (matrix_reindex_condition.exi_106 W) ^ 2 + isi_100 (matrix_reindex_condition.top W) ^ 2 + 2 * matrix_family_bilinear_form (matrix_reindex_condition.exi_106 W) (matrix_reindex_condition.top W) = 0 := by
    rw [← norm_add_sq_1, hnt, prime_local_map_zero]; ring
  have hip := abs_bilinear_form_le_1 (matrix_reindex_condition.exi_106 W) (matrix_reindex_condition.top W)
  have has_independent_restrictions : -(isi_100 (matrix_reindex_condition.exi_106 W) * isi_100 (matrix_reindex_condition.top W)) ≤ matrix_family_bilinear_form (matrix_reindex_condition.exi_106 W) (matrix_reindex_condition.top W) := by
    linarith [neg_abs_le (matrix_family_bilinear_form (matrix_reindex_condition.exi_106 W) (matrix_reindex_condition.top W))]
  have h1 : (isi_100 (matrix_reindex_condition.exi_106 W) - isi_100 (matrix_reindex_condition.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : isi_100 (matrix_reindex_condition.exi_106 W) - isi_100 (matrix_reindex_condition.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem scale_radius_of_nat_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L}
    {y : w.W.M.F} {r : ℕ} (hy : is_bounded_integral_filtration y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    scale_radius_condition_1 y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have height_ratio_le : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [height_ratio_le]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have ball_subset_of_local_bounds : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast ball_subset_of_local_bounds) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem reduction_bounds_of_modulus {X S B T c ReductionBounds derivation_y_eq m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : ReductionBounds ≤ B) (hlo_117 : derivation_y_eq ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    ReductionBounds + derivation_y_eq + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have h_loc_24386 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have exh_100 : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have hle_124 : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have h_le_4943 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [h_le_4943]
    nlinarith only [h1, hm1]
  have h_subset_83 : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right h_subset_83 hS0.le
    exact mul_le_mul this exh_100 hle_124 (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have adj_101 : 0 ≤ T := hc0.trans hc
  have h3 : derivation_y_eq ≤ X * (X + 1) := hlo_117.trans (mul_le_mul h_subset_83 (by linarith only [hT]) (by linarith only [adj_101]) h_loc_24386)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have evr_100 : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have blm_100 : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left evr_100 h_loc_24386
      nlinarith only [this]
    nlinarith only [a1, evr_100, blm_100, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg h_loc_24386 8]

private theorem feature_ratio_le_half {X S finite_feature_condition T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (pol_110 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (h_loc_24104 : finite_feature_condition ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * finite_feature_condition / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have h_loc_24386 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have adj_101 : 0 < T := by linarith only [pol_110]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * finite_feature_condition ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * finite_feature_condition ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left h_loc_24104 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos h_loc_24386 11]
  have h5 : c * finite_feature_condition * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, adj_101]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_pair_sum : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L}
  {cN : Fin k → ℤ} {D : weighted_atlas_transform.Data_1 w.W.M k}

theorem galois_scale_base_estimate (hI : GaloisScaleData w ω n T pair_indexed_matrix h_le_7469 τ h_arg_6757 ε e₁ R B j scaled_pair_sum b k V cN D) :
    ∀ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sum_weight_family_integrals n b - 10 * (e₁ + 3) * T ≤ matrix_family_bilinear_form (D.z v) (matrix_reindex_condition.exi_106 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro matrix_reindex_condition htop v
  have hT := hI.hT
  have pol_110 : (1 : ℝ) ≤ T := by linarith only [hT]
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have h_le_2125 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [prime_measure_eq_4]) hε0.le
      linarith only [h5, hI.hε]
  have h_loc_391 : 1 ≤ pair_indexed_matrix := by linarith only [hI.hundred_le_matrix_index]
  have hR1 : 1 ≤ R := by linarith only [hI.quadratic_scale_le_radius, show 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_loc_15053 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have h_le_5569 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, h_loc_15053]
  have h_loc_22745 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_eq_finrank_1, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have h_le_3102 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, h_loc_22745]; push_cast; linarith only [hI.hcard]
  have hnN : isi_100 (matrix_reindex_condition.exi_106 w.W) = isi_100 (matrix_reindex_condition.top w.W) := top_norm_eq _ matrix_reindex_condition
  have h_le_6081 : 0 ≤ isi_100 (matrix_reindex_condition.exi_106 w.W) := matrix_norm_nonneg _
  have h_le_8741 : isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_le_1533 : isi_100 (matrix_reindex_condition.exi_106 w.W) ≤ T := by
    have h_le_3293 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_le_6081 (by linarith only [hT]) two_ne_zero).1 (h_le_8741.trans h_le_3293)
  have h_le_4233 : 1 ≤ pair_indexed_matrix * T := by nlinarith only [h_loc_391, pol_110]
  have h_le_3229 : pair_indexed_matrix * T ≤ R := by
    have : pair_indexed_matrix * T ≤ (pair_indexed_matrix * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_le_4233]) h_le_4233
    linarith only [this, hI.quadratic_scale_le_radius, show (pair_indexed_matrix * T) ^ 2 = pair_indexed_matrix ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with h_loc_21112
  have hB0 : 0 ≤ B := le_trans (w.lie_word_height_nonneg (hI.hfin v)) (hI.hD v)
  have h_le_5366 : 100 ≤ X := by linarith only [h_loc_21112, hR1, hB0, hT]
  have h_loc_24386 : 0 < X := by linarith only [h_le_5366]
  have h_le_169 : T ≤ X := by linarith only [h_loc_21112, hR1, hB0]
  have hBX : B ≤ X := by linarith only [h_loc_21112, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with h_arg_10577
  have he'0 : 0 < e' := by positivity
  have h_le_734 : e' ≤ 1 := by
    rw [h_arg_10577, div_le_one (by positivity)]; linarith only [h_le_5366]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have h_loc_7353 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have h_le_8548 : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, h_le_5366]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h_loc_7353, h_le_5366])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with h_arg_13908
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) h_loc_7353
  set S : ℝ := 200 * X ^ 3 with h_loc_17124
  have hS0 : 0 < S := by positivity
  have h_le_4943 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_le_5366])
    nlinarith only [this, h_loc_24386]
  have h_loc_15843 := nilpotent_counterexample_bound w matrix_reindex_condition pol_110 he'0 h_le_734 h_le_1533
  obtain ⟨y, exists_map_of_commuting_action, h_loc_12911, hlo_117, hdy, -⟩ := w.exists_nearby_bounded_point h_loc_15843 prime_bound_le
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_arg_10577]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_169 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_5366])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_5366])
    rw [h1, h_loc_17124]
    nlinarith only [h2, h3, h4, h_loc_24386]
  have h_loc_13444 : scale_radius_condition_1 y δ S := scale_radius h_loc_12911 hyS
  have h_le_8158 : scale_radius_condition_1 (D.z v) δ S := by
    rw [h_arg_13908]
    refine scale_radius_of_nat_le (D.int v) hm1 ?_
    linarith only [hI.hR v, h_loc_21112, hB0, hT, h_le_4943, h_loc_17124]
  have h_le_3439 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_5366])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_5366])
    linarith only [h3, h4, h_loc_17124]
  obtain ⟨-, h_loc_12141, -⟩ := w.height_add_le_sum_with_log_error prime_bound_le h_le_3439 (hI.hfin v) exists_map_of_commuting_action h_le_8158 h_loc_13444
  have hK0 : 0 < T / (4 * S) := by positivity
  have uniform_intermediate_valuation_condition_1 := w.exceptional_prime_card_bound hI.hω (fun q => w.local_pair_estimate q (D.z v) y S)
    (fun q => (ArithmeticMeasure_5.residue_pair_dist_estimate w q (hI.hfin v) exists_map_of_commuting_action hS0).1) h_loc_12141 hK0
  have h_loc_24104 : w.height_1 (D.z v) + w.height_1 y + w.extension_set_of_finset * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have h_loc_15926 : 0 ≤ w.extension_set_of_finset := le_trans (by linarith only [hD1]) w.card_domain_le_bound
    exact reduction_bounds_of_modulus (m := (m : ℝ)) h_le_5366 h_loc_17124 hBX h_le_169 hI.extension_size_le h_loc_15926 (hI.hD v)
      (hlo_117.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) h_le_8548
  have h_loc_19166 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_loc_24386.le ?_ 90) hI.hΛ
    nlinarith only [h_loc_24386, prime_measure_eq_4]
  have h_loc_13512 := feature_ratio_le_half h_le_5366 h_loc_17124 pol_110 h_le_5569 (by linarith only [hD1]) h_loc_19166 h_loc_24104
  obtain ⟨P, h_loc_14536, h_arg_6992, h_loc_10111⟩ :=
    indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (hI.outside_exceptional_primes v) uniform_intermediate_valuation_condition_1) (by linarith only [h_loc_13512, h_le_2125])
  have h_mem_1216 : P ∈ w.GermExpressionBound := hI.hω (Finset.mem_coe.2 h_loc_14536)
  obtain ⟨E, hE⟩ := hI.exists_residue_coordinates P h_loc_14536
  have h7 := ω.seven_le_mem P h_loc_14536
  have hd := h_arg_6992 E hE
  have h_le_3985 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have eva_108 : ((none, scaled_pair_sum) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), scaled_pair_sum) := by simp
  have hU : siegel_uniformization_1 fun o i =>
      row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert uniform_row_transvection hE.1 eva_108 ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨CompatibleTorsionAction, hLc⟩ : ∃ CompatibleTorsionAction : (w.A.res P).M.F, CompatibleTorsionAction = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
      (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have h_le_6417 : dist (w.dist_le_of_rare_residue_error P (D.z v)) CompatibleTorsionAction ≤ e₁ := by rw [hLc]; exact hd
  have h_loc_18941 : ∑ i, Cone.paired_integrals_eq_diagonal P n (b i) = sum_weight_family_integrals n b :=
    (prime_power_bounds_eq w.exists_int_of_linear_tests b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.prime_lower_bound P h_loc_14536)⟩)).2
  have h_le_971 : -sum_weight_family_integrals n b ≤ matrix_family_bilinear_form CompatibleTorsionAction (matrix_reindex_condition.exi_106 (w.A.res P)) := by
    rw [hLc, ← h_loc_18941]; exact prime_power_uniformity w.exists_derivation_over_algebraic_extension P h7 hI.hb hU matrix_reindex_condition
  have four_mul_sq_le_size : isi_100 CompatibleTorsionAction ≤ pair_indexed_matrix * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have hlo_200 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have height_bound_prod : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul h_le_3102 (hI.hn P h_loc_14536) hlo_200 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt height_bound_prod
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P h7 hI.hb (ϱ := pair_indexed_matrix.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.weight_le i 0 μ)) hU
    have h_loc_5028 : ((pair_indexed_matrix.toNNReal : ℝ≥0) : ℝ) = pair_indexed_matrix := Real.coe_toNNReal _ (by linarith only [h_loc_391])
    rw [h_loc_5028] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_loc_391]))
  have h_loc_10360 : isi_100 (w.dist_le_of_rare_residue_error P (D.z v)) = isi_100 (D.z v) := (w.projection_preserves_coordinate_and_size h_mem_1216 (D.z v)).2
  have h_loc_16777 : isi_100 (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.dist_le_of_rare_residue_error P (D.z v)) CompatibleTorsionAction 0
    have e1 : isi_100 (w.dist_le_of_rare_residue_error P (D.z v)) = dist (w.dist_le_of_rare_residue_error P (D.z v)) 0 := rfl
    have e2 : isi_100 CompatibleTorsionAction = dist CompatibleTorsionAction 0 := rfl
    have weight_le : pair_indexed_matrix ≤ pair_indexed_matrix * T := le_mul_of_one_le_right (by linarith only [h_loc_391]) pol_110
    linarith only [h1, e1, e2, h_le_6417, four_mul_sq_le_size, h_loc_10360, hI.he₁, h_le_3229, weight_le, h_loc_21112, hB0, hT]
  have h_loc_15619 : w.dist_le_of_rare_residue_error P (matrix_reindex_condition.exi_106 w.W) = matrix_reindex_condition.exi_106 (w.A.res P) := by
    unfold FilteredNilpotentGenerators.exi_106
    rw [w.residue_projection_smul_1 h_mem_1216, w.finite_coordinate_element_residue h_mem_1216]
  have h_loc_16944 : isi_100 (matrix_reindex_condition.exi_106 (w.A.res P)) = isi_100 (matrix_reindex_condition.exi_106 w.W) := by
    rw [← h_loc_15619]; exact (w.projection_preserves_coordinate_and_size h_mem_1216 _).2
  have noe_100 := ArithmeticMeasure_5.residue_pair_dist_estimate w (w.pair_of_node_eq_some P h_mem_1216) (hI.hfin v) exists_map_of_commuting_action hS0
  have h_mem_2364 : dist (D.z v) y ^ 2 ≤ dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.dist_le_of_rare_residue_error P y) ^ 2 +
      8 * S * w.local_pair_estimate (w.pair_of_node_eq_some P h_mem_1216) (D.z v) y S := by
    rw [w.residue_map_eq_of_prime h_mem_1216, w.residue_map_eq_of_prime h_mem_1216]; exact noe_100.2.2
  have hcol : w.local_pair_estimate (w.pair_of_node_eq_some P h_mem_1216) (D.z v) y S < T / (4 * S) := h_loc_10111 h_mem_1216
  have hC : 4 * S * w.local_pair_estimate (w.pair_of_node_eq_some P h_mem_1216) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have valuation_aeval_eq_one_map := dist_sq_eq_symm_integral (D.z v) y
  have scaled_matrix_intertwining := dist_sq_eq_symm_integral (w.dist_le_of_rare_residue_error P (D.z v)) (w.dist_le_of_rare_residue_error P y)
  rw [h_loc_10360, (w.projection_preserves_coordinate_and_size h_mem_1216 y).2] at scaled_matrix_intertwining
  have h_le_6756 : matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P (D.z v)) (w.dist_le_of_rare_residue_error P y) ≤ matrix_family_bilinear_form (D.z v) y + T := by
    linarith only [h_mem_2364, valuation_aeval_eq_one_map, scaled_matrix_intertwining, hC]
  have hdist : dist y (matrix_reindex_condition.exi_106 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_arg_10577]
  have hdr : dist (w.dist_le_of_rare_residue_error P y) (matrix_reindex_condition.exi_106 (w.A.res P)) ≤ dist y (matrix_reindex_condition.exi_106 w.W) := by
    rw [← h_loc_15619]; exact w.residue_measure_estimate P _ _
  have hA : isi_100 (D.z v) * dist y (matrix_reindex_condition.exi_106 w.W) ≤ 3 / 8 := by
    have := mul_le_mul h_loc_16777 hdist dist_nonneg (by linarith only [h_loc_24386])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : isi_100 (w.dist_le_of_rare_residue_error P (D.z v)) * dist (w.dist_le_of_rare_residue_error P y) (matrix_reindex_condition.exi_106 (w.A.res P)) ≤ 3 / 8 := by
    rw [h_loc_10360]; exact (mul_le_mul_of_nonneg_left hdr (matrix_norm_nonneg _)).trans hA
  have h_loc_22028 : isi_100 (D.z v) * dist (matrix_reindex_condition.exi_106 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : isi_100 (matrix_reindex_condition.exi_106 (w.A.res P)) * dist (w.dist_le_of_rare_residue_error P (D.z v)) CompatibleTorsionAction ≤ e₁ * T := by
    rw [h_loc_16944, mul_comm]; exact mul_le_mul h_le_6417 h_le_1533 h_le_6081 h_le_3985
  have h2 := pairing_sub_profile_bound (matrix_reindex_condition.exi_106 (w.A.res P)) (w.dist_le_of_rare_residue_error P (D.z v)) CompatibleTorsionAction
  rw [matrix_family_pairing_comm (matrix_reindex_condition.exi_106 (w.A.res P)) (w.dist_le_of_rare_residue_error P (D.z v)), matrix_family_pairing_comm (matrix_reindex_condition.exi_106 (w.A.res P)) CompatibleTorsionAction] at h2
  have h4 := pairing_sub_profile_bound (w.dist_le_of_rare_residue_error P (D.z v)) (w.dist_le_of_rare_residue_error P y) (matrix_reindex_condition.exi_106 (w.A.res P))
  have h5 := pairing_sub_profile_bound (D.z v) (matrix_reindex_condition.exi_106 w.W) y
  have h2' := (abs_le.1 h2).1
  have h_loc_2751 := (abs_le.1 h4).1
  have h_le_825 := (abs_le.1 h5).1
  have h_loc_17865 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_le_3985, pol_110]
  linarith only [h_le_971, h2', h_loc_2751, h_le_825, h_le_6756, hA', h_loc_22028, hB', h_loc_17865]

end com_125.Field.Quantitative_1
