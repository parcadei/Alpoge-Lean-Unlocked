module

public import P.PeriodUniformization_M53389
public import P.ProjectiveWeightedValue_M69870
public import P.GaloisRowUpdate_M42384
import P.HomogeneousFormBound_M62594
import P.ScaleRadius_M59346
import P.WeightedFiberEstimateOfEntropy_M61922
import P.PrimePowerBoundsEq_M87313
import P.HomogeneousSpanEqCoreRelation_M00286
import P.UniformFamilyIntegralBound_M08896
import P.EventuallyAndOfFieldExtensions_M51302
import P.DistResidueMapLe_M30227
import P.ExistsBranchedFibersAndPullback_M63367
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.ResidueClassTopology
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

private theorem reindex_residue_eq (w : FlatUltrafilterModel) (P : Nat.Primes) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    w.A.map_105 P (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) = matrix_reindex_condition.exi_106 (w.A.res P) := by
  unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
  rw [map_to_residue_field_smul, DenseRationalPlaceSystem.map_to_residue_field_apply_of_eventual_model _ _ (eventual_residue_model_top _)]

private theorem residue_matrix_counterexample_condition (w : FlatUltrafilterModel) (P : Nat.Primes) (matrix_reindex_condition : FilteredNilpotentGenerators) :
    (w.core P).exi_102 (matrix_reindex_condition.exi_106 (w.core P).W') = matrix_reindex_condition.exi_106 (w.A.res P) := by
  unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
  rw [Core.map_smul_residue]
  congr 1
  exact (w.core P).F _ (eventual_residue_model_top _)

variable (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix lo hi h_le_7469 τ h_arg_6757 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (c : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.A.M k)

private theorem scale_radius_of_bounded_filtration {A : DenseRationalPlaceSystem} {y : A.M.F} {r : ℕ} (hy : is_bounded_integral_filtration y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : scale_radius_condition_1 y (1 / (m : ℝ)) S := by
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

private theorem siegel_uniformization_row_add {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → characteristic_locus → ZMod m} (hE : siegel_uniformization_1 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    siegel_uniformization_1 fun o α => row_transvection E i j' s α o := by
  have h := Ari_102.number_field_zeta_condition.ResidueIntegration_1.siegel_uniformization_unit_shear hE hij (isUnit_one (M := ZMod m)) s
  simpa only [row_transvection, one_mul] using h

private theorem local_test_eq_top {K : Type} [Field K] (W : NormalizedMeasureAction K) (matrix_reindex_condition : FilteredNilpotentGenerators) :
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

private theorem finite_family_estimate_option_sum {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    sum_weight_family_integrals n b = sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) + (weight_family_integral n (b none) +
      sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold sum_weight_family_integrals
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem feature_product_le_scale {X S finite_feature_condition T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (pol_110 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (h_loc_24104 : finite_feature_condition ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * finite_feature_condition ≤ T * Λ := by
  have h_loc_24386 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * finite_feature_condition ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left h_loc_24104 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left h_le_3902 pol_110
  linarith only [h1, h2, h4, hΛ, h5]

private theorem reduction_error_bound {X S B T ReductionBounds derivation_y_eq m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : ReductionBounds ≤ B) (hlo_117 : derivation_y_eq ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    ReductionBounds + derivation_y_eq + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have h_loc_24386 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have exh_100 : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exh_100.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this h_loc_24386
      _ = X ^ 7 := by ring
  have h_le_3515 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, h_le_3515, hDz, hlo_117, hB, hT]

theorem modular_weight_family_bound (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, nonnegative_function_family_bound n (b α))
    (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (he₁ : e₁ ≤ pair_indexed_matrix)
    (quadratic_scale_le_radius : pair_indexed_matrix ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (hτ : 0 ≤ τ) (tau_le : τ ≤ h_arg_6757) (galois_error_le_half : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_arg_6757 ≤ 1 / 2)
    (hc : Function.Injective c) (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ matrix_reindex_condition : FilteredNilpotentGenerators, isi_100 (matrix_reindex_condition.top w.A.toNormalizedMeasureAction) ^ 2 ≤ 3 * T → ∀ v,
      -(sum_weight_family_integrals n (fun b' : σ₁ => b (some (.inr b'))) + (weight_family_integral n (b none) +
        sum_weight_family_integrals n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        matrix_family_bilinear_form (D.z v) (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
  intro matrix_reindex_condition htop v
  have pol_110 : (1 : ℝ) ≤ T := by linarith only [hT]
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_2125 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [prime_measure_eq_4]) hε0.le
      linarith only [h5, hε]
  have h_loc_391 : 1 ≤ pair_indexed_matrix := by linarith only [hundred_le_matrix_index]
  have hR1 : 1 ≤ R := by linarith only [quadratic_scale_le_radius, show 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 by positivity]
  have hnN : isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) = isi_100 (matrix_reindex_condition.top w.A.toNormalizedMeasureAction) := local_test_eq_top _ matrix_reindex_condition
  have h_le_6081 : 0 ≤ isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := matrix_norm_nonneg _
  have h_le_8741 : isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_le_1533 : isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) ≤ T := by
    have h_le_3293 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_le_6081 (by linarith only [hT]) two_ne_zero).1 (h_le_8741.trans h_le_3293)
  have h_le_4233 : 1 ≤ pair_indexed_matrix * T := by nlinarith only [h_loc_391, pol_110]
  have h_le_3229 : pair_indexed_matrix * T ≤ R := by
    have : pair_indexed_matrix * T ≤ (pair_indexed_matrix * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_le_4233]) h_le_4233
    linarith only [this, quadratic_scale_le_radius, show (pair_indexed_matrix * T) ^ 2 = pair_indexed_matrix ^ 2 * T ^ 2 by ring]
  have h_mem_1236 : isi_100 (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, h_arg_10824, hP₀⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (outside_exceptional_primes v) (lt_of_le_of_lt h_le_2125 (by norm_num))
    obtain ⟨E₀, h_loc_16118⟩ := exists_residue_coordinates P₀ h_arg_10824
    have h7 := ω.seven_le_mem P₀ h_arg_10824
    have hd := hP₀ E₀ h_loc_16118
    have hU := siegel_uniformization_row_add h_loc_16118.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.uniform_family_integral_bound P₀ h7 hb (ϱ := pair_indexed_matrix.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (weight_le α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have hlo_200 : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have height_bound_prod : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ h_arg_10824) hlo_200 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt height_bound_prod
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have h_loc_5028 : ((pair_indexed_matrix.toNNReal : ℝ≥0) : ℝ) = pair_indexed_matrix := Real.coe_toNNReal _ (by linarith only [h_loc_391])
    rw [h_loc_5028] at hnl
    have h_loc_17765 : isi_100 (w.homogeneous_mem_span_of_degree_gt P₀ n b (row_transvection E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ pair_indexed_matrix * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_loc_391]))
    have h_loc_16003 : isi_100 (w.A.map_105 P₀ (D.z v)) ≤ e₁ + pair_indexed_matrix * T := by
      generalize w.homogeneous_mem_span_of_degree_gt P₀ n b (row_transvection E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd h_loc_17765
      have h1 := dist_triangle (w.A.map_105 P₀ (D.z v)) L 0
      have e1 : isi_100 (w.A.map_105 P₀ (D.z v)) = dist (w.A.map_105 P₀ (D.z v)) 0 := rfl
      have e2 : isi_100 L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, h_loc_17765, e2]
    rw [DenseRationalPlaceSystem.integrality_test_map_residue] at h_loc_16003
    linarith only [h_loc_16003, he₁, h_loc_391, pol_110, h_le_3229, show pair_indexed_matrix ≤ pair_indexed_matrix * T from le_mul_of_one_le_right (by linarith only [h_loc_391]) pol_110]
  set X : ℝ := R + B + T + 100 with h_loc_21112
  have hB0 : 0 ≤ B := le_trans (w.d.degree_nonneg_of_rank_zero (hfin v)) (hD v)
  have h_le_5366 : 100 ≤ X := by linarith only [h_loc_21112, hR1, hB0, hT]
  have h_loc_24386 : 0 < X := by linarith only [h_le_5366]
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
  have h_le_4943 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_le_5366])
    nlinarith only [this, h_loc_24386]
  have h_loc_15843 := nilpotent_counterexample_bound w matrix_reindex_condition pol_110 he'0 h_le_734 h_le_1533
  obtain ⟨y, exists_map_of_commuting_action, h_loc_12911, hlo_117, hdy, -⟩ := w.exists_nearby_bounded_point h_loc_15843 prime_bound_le
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_arg_10577]; field_simp; ring
    have h_le_169 : T ≤ X := by linarith only [h_loc_21112, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_169 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_5366])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_5366])
    rw [h1, h_loc_17124]
    nlinarith only [h2, h3, h4, h_loc_24386]
  have h_loc_13444 : scale_radius_condition_1 y δ S := scale_radius h_loc_12911 hyS
  have h_le_8158 : scale_radius_condition_1 (D.z v) δ S := by
    rw [h_arg_13908]
    refine scale_radius_of_bounded_filtration (D.int v) hm1 ?_
    linarith only [hR v, h_loc_21112, hB0, hT, h_le_4943, h_loc_17124]
  have h_le_3439 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_5366])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_5366])
    linarith only [h3, h4, h_loc_17124]
  obtain ⟨-, h_loc_12141, -⟩ := w.height_add_le_sum_with_log_error prime_bound_le h_le_3439 (hfin v) exists_map_of_commuting_action h_le_8158 h_loc_13444
  set finite_feature_condition : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with h_arg_2508
  have hK0 : 0 < T / (4 * S) := by positivity
  have uniform_intermediate_valuation_condition_1 := ω.weighted_markov_bound (fun P => w.A.homogeneous_gradient_estimate P (D.z v) y) (fun P => DenseRationalPlaceSystem.scale_expression_nonneg P _ _) hK0 (h_loc_12141 ω.S)
  have h_loc_24104 : finite_feature_condition ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have h_le_169 : T ≤ X := by linarith only [h_loc_21112, hR1, hB0]
    have hBX : B ≤ X := by linarith only [h_loc_21112, hR1, hT]
    have := reduction_error_bound (m := (m : ℝ)) h_le_5366 h_loc_17124 hBX h_le_169 (hD v) hlo_117 (by exact_mod_cast hm1) h_le_8548
    exact this
  have h_loc_19166 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_loc_24386.le ?_ 80) hΛ
    nlinarith only [h_loc_24386, prime_measure_eq_4]
  have h_loc_9582 := feature_product_le_scale h_le_5366 h_loc_17124 pol_110 h_loc_19166 h_loc_24104
  have h_loc_13512 : finite_feature_condition / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have h_le_3902 : 0 < ω.Λ := ω.lambda_pos
    have h_le_72 : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ h_le_72]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [h_loc_9582, show finite_feature_condition * (8 * S) = 8 * S * finite_feature_condition by ring]
  obtain ⟨P, h_loc_14536, h_arg_6992, h_loc_10111⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω (outside_exceptional_primes v) uniform_intermediate_valuation_condition_1) (by linarith only [h_loc_13512, h_le_2125])
  obtain ⟨E, hE⟩ := exists_residue_coordinates P h_loc_14536
  have h7 := ω.seven_le_mem P h_loc_14536
  have hd := h_arg_6992 E hE
  have h_le_3985 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := siegel_uniformization_row_add hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.homogeneous_form_bound (w.sys P h7) hb hU matrix_reindex_condition
  have h_loc_18941 : ∑ α, Cone.paired_integrals_eq_diagonal P n (b α) = sum_weight_family_integrals n b := by
    have := (prime_power_bounds_eq w.exists_int_of_linear_tests b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P h_loc_14536)⟩)).2
    exact this
  have h_le_971 : matrix_family_bilinear_form (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (matrix_reindex_condition.exi_106 (w.A.res P)) ≥ -sum_weight_family_integrals n b := by
    rw [w.homogeneous_span_eq_core_relation P h7, ← residue_matrix_counterexample_condition w P matrix_reindex_condition, ((w.core P).preserves_pairing_and_invariant _ _).1, ← h_loc_18941]
    exact hneg
  generalize w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd h_le_971
  have h_loc_16944 : isi_100 (matrix_reindex_condition.exi_106 (w.A.res P)) = isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
    rw [← reindex_residue_eq, DenseRationalPlaceSystem.integrality_test_map_residue]
  have hnz : isi_100 (w.A.map_105 P (D.z v)) = isi_100 (D.z v) := DenseRationalPlaceSystem.integrality_test_map_residue _ _
  have h2 := pairing_sub_profile_bound (matrix_reindex_condition.exi_106 (w.A.res P)) (w.A.map_105 P (D.z v)) L
  have h3 := (SubspaceDegree.gradient_square_bound w.d prime_bound_le (hfin v) exists_map_of_commuting_action h_le_8158 h_loc_13444 P).2
  have h4 := pairing_sub_profile_bound (w.A.map_105 P (D.z v)) (w.A.map_105 P y) (matrix_reindex_condition.exi_106 (w.A.res P))
  have h5 := pairing_sub_profile_bound (D.z v) (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) y
  have hdr : dist (w.A.map_105 P y) (matrix_reindex_condition.exi_106 (w.A.res P)) ≤ dist y (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
    rw [← reindex_residue_eq]; exact w.dist_residue_map_le_1 P _ _
  have hdist : dist y (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_arg_10577]
  have h_loc_16777 : isi_100 (D.z v) ≤ 2 * X := by linarith only [h_mem_1236, h_loc_21112, hB0, hT]
  have hA : isi_100 (D.z v) * dist y (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) ≤ 3 / 8 := by
    have := mul_le_mul h_loc_16777 hdist dist_nonneg (by linarith only [h_loc_24386])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) ≤ e₁ * T := mul_le_mul_of_nonneg_left h_le_1533 h_le_3985
  have hC : 4 * S * w.A.homogeneous_gradient_estimate P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using h_loc_10111)
    linarith only [this, show w.A.homogeneous_gradient_estimate P (D.z v) y * (4 * S) = 4 * S * w.A.homogeneous_gradient_estimate P (D.z v) y by ring]
  have hD1 : dist (w.A.map_105 P (D.z v)) L ≤ e₁ := hd
  have hB' : isi_100 (matrix_reindex_condition.exi_106 (w.A.res P)) * dist (w.A.map_105 P (D.z v)) L ≤ e₁ * isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) := by
    rw [h_loc_16944, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 h_le_6081
  have hA' : isi_100 (w.A.map_105 P (D.z v)) * dist (w.A.map_105 P y) (matrix_reindex_condition.exi_106 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (matrix_norm_nonneg _)).trans hA
  have h_loc_22028 : isi_100 (D.z v) * dist (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [matrix_family_pairing_comm (matrix_reindex_condition.exi_106 (w.A.res P)) (w.A.map_105 P (D.z v)), matrix_family_pairing_comm (matrix_reindex_condition.exi_106 (w.A.res P)) L] at h2
  rw [← finite_family_estimate_option_sum]
  have h2' := (abs_le.1 h2).1
  have h_loc_2751 := (abs_le.1 h4).1
  have h_le_825 := (abs_le.1 h5).1
  have h_loc_17865 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_le_3985, pol_110]
  linarith only [h_le_971, h2', h3, h_loc_2751, h_le_825, hA', h_loc_22028, hB, hB', hC, h_loc_17865]

end com_125.ResidueClassTopology
