module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.DisjointFamilyEstimate_M10878
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.ThetaIntervalEstimate_M67300
public import P.ProjectiveResidueFormBound_M04298
public import P.FamilyBoundSmul_M43210
public import P.DenMulMatrixEqOne_M29024
public import P.ExistsExponentialCountingParameters_M52070
public import P.ReduceLieEquationsNeZero_M28180
public import P.BoundedParameterSetOfLoc_M68071
public import P.WeightLeOfValuationLe_M20557
public import P.WeightedSetProfileIntegral_M28837

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeIntegrability_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : characteristic_locus → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : characteristic_locus → ZMod (p ^ n)}


def projective_profile_pairing (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (projective_family_weight N (a - c) m))

set_option maxHeartbeats 800000 in
theorem projective_estimate_of_not_mem (hW : pri_102) (ha : ∀ w, nonnegative_function_family_bound n (a w)) (hc : ∀ w, nonnegative_function_family_bound n (c w))
    (hac : ∀ w m, ∀ μ ∈ ima_100 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (wed_100 : v ∉ N) (hF : projective_direction_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : characteristic_locus → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = ima_100 p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, nonnegative_function_family_bound n (a' w) ∧ nonnegative_function_family_bound n (c' w)) →
      (∀ w m, ∀ μ ∈ ima_100 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ ima_100 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → nonnegative_function_family_bound n φ →
      (∀ m, ∀ μ ∈ ima_100 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * weighted_set_profile U γ m μ = projective_family_weight N (a' - c') m μ ∧
        piecewise_weighted_profile n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ = aggregate_projective_profiles N a' c' m μ) →
      t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a c) +
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a - c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) +
          N.card * t * matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) y₀ - 3 * t * projective_profile_pairing p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (t • witt_lift_matrix_condition W (exi_114 L Z')) (theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) +
          matrix_family_bilinear_form (t • witt_lift_matrix_condition W (exi_114 L Z')) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          matrix_family_bilinear_form (t • witt_lift_matrix_condition W (exi_114 L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with h_arg_1200
  set Λ : ℝ := (rea_101 p).real Set.univ with h_arg_9361
  set G : ℝ := projective_profile_pairing p n N a c with h_loc_7129
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by rw [h_arg_1200]; exact_mod_cast hk
  have h_le_3902 : 0 ≤ Λ := measureReal_nonneg
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ h_loc_6669 pairwise_disjoint_1 hUc h_le_1262 hst h_le_8098 nonvanishing_on_closed_ball_of_frequently hγ hφ hrel
  have hUI : ∀ i, U i ⊆ ima_100 p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo hle_130 hlo using h_le_1262
  have ha' : ∀ w, nonnegative_function_family_bound n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, nonnegative_function_family_bound n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with h_arg_11472
  have he0 : 0 ≤ e := by positivity
  have h_le_7055 : e * k = 1 := by rw [h_arg_11472]; field_simp
  have h_loc_4200 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left prime_measure_eq_4 he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [h_arg_11472, h_arg_1200]
  have h_loc_809 : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← h_arg_1200, ← h_arg_11472]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h_loc_809]; push_cast; rw [← h_arg_1200, ← h_arg_11472]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with h_arg_5327
  set ℓ : ι → ℝ := fun i => prime_profile_value p (recursive_weight_bound (U i)) with h_arg_12439
  set inu_100 : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with h_arg_6645
  have h_ne_zero_134 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ inu_100 i ∧ inu_100 i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [h_arg_6645, NNReal.coe_min]; exact min_le_left _ _⟩
  have h_le_3004 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have hlt_200 : ∀ i, 0 ≤ hi i := fun i => by simp only [h_arg_5327]; nlinarith [hle_130 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := hle_130 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [h_arg_5327]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • witt_lift_matrix_condition W (exi_114 L Z') with h_arg_1444
  have h_loc_8839 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + inu_100 q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) x (theta_scalar_extension S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := projective_window_estimate S (N := N) hW (h_loc_6669 q.2) (hUI q.2) (hle_130 q.2) (hlt_200 q.2) (hlo q.2) hm hk hE wed_100 hF t hZ'
    rw [← h_arg_1200, ← h_arg_11472] at h
    have h_ne_zero_669 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_669
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : inu_100 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc inu_100 q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (h_ne_zero_134 q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg exc_101 (h_ne_zero_134 q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [h_arg_12439, h_arg_6645] at h hb ⊢
    linarith
  have h_loc_11782 := Finset.sum_le_sum h_loc_8839
  rw [Finset.sum_sub_distrib] at h_loc_11782
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set WeightedIrreducibilityBounds : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with h_arg_1881
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with h_arg_3178
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * inu_100 q.2 * ℓ q.2 with h_arg_1651
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + inu_100 q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * WeightedIrreducibilityBounds + (1 - 3 * e) * St := by
    rw [h_arg_1881, h_arg_1651, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [h_arg_3178, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at h_loc_11782
  have h_le_8644 : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (h_ne_zero_134 q.2)
  have h_le_7806 : St ≤ t * S0 := by
    rw [h_arg_1651, h_arg_3178, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (h_ne_zero_134 q.2)
      have h_ne_zero_669 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 h_ne_zero_669
      linarith
  have hτ : ∀ m, prime_profile_value p (weighted_set_profile U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (weighted_set_profile_integral hW h_loc_6669 hUI γ m).2
  have h_loc_22687 : ∑ m ∈ Finset.range n, (m : ℝ) * prime_profile_value p (weighted_set_profile U γ m) = WeightedIrreducibilityBounds := by
    rw [h_arg_1881, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_loc_8459 : ∑ m ∈ Finset.range n, prime_profile_value p (weighted_set_profile U γ m) = S0 := by
    rw [h_arg_3178, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have h_loc_17351 : paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a' c') = paired_integrals_eq_diagonal p n φ + WeightedIrreducibilityBounds + e * S0 := by
    rw [piecewise_profile_error_bound hW h_loc_6669 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := aggregate_projective_profiles N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_22687, h_loc_8459]
    ring
  have hG' : projective_profile_pairing p n N a' c' = (1 - 2 * e) * S0 := by
    unfold projective_profile_pairing
    rw [← h_loc_8459, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mean_square_eq_scaled_profile hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have h_mem_1204 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a' - c') m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [h_arg_1651, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := weighted_profile_comparison hW h_loc_6669 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t h_le_3004
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with h_arg_4588
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have h_loc_23442 : paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a c) ≤ paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a' c') + D' := by
    have aev_102 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_arg_4588]; ring
    unfold com_125.Cone.paired_integrals_eq_diagonal
    rw [← aev_102, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, integral_finset⟩ := aggregate_projective_profiles_le (N := N) ha hc j
    obtain ⟨par_101, card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := aggregate_projective_profiles_le (N := N) ha' hc' j
    refine integral_comparison_of_pointwise_le hm1 par_101 integral_finset finite_group_eq hD0 fun μ hμ => ?_
    have := aggregate_profile_difference_le (N := N) j μ fun w => nonvanishing_on_closed_ball_of_frequently w j μ hμ
    rw [← h_arg_1200] at this
    linarith [le_abs_self ((aggregate_projective_profiles N a c j μ : ℝ) - aggregate_projective_profiles N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, nonnegative_function_family_bound n (a₁ w)) → (∀ w, nonnegative_function_family_bound n (c₁ w)) →
      ∀ m, Measurable (projective_family_weight N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_projective_family_weight_1 m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have h_mem_2263 : ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a - c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N (a' - c') m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have aev_102 : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_arg_4588]; ring
    rw [← aev_102, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := int_112 (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => projective_family_weight_le_card_mul (N := N) hW _ m hμ)
      (fun μ hμ => projective_family_weight_le_card_mul (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := abs_projective_weight_sub_le (N := N) m μ fun w => nonvanishing_on_closed_ball_of_frequently w m μ hμ
        rw [← h_arg_1200] at this
        linarith [le_abs_self ((projective_family_weight N (a - c) m μ : ℝ) - projective_family_weight N (a' - c') m μ)]) t
    exact h
  have h_le_1694 : projective_profile_pairing p n N a' c' ≤ G + D' := by
    rw [h_loc_7129]
    have aev_102 : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h_arg_4588]; ring
    unfold projective_profile_pairing
    rw [← aev_102, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine integral_comparison_of_pointwise_le (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => projective_family_weight_le_card_mul (N := N) hW _ m hμ)
      (fun μ hμ => projective_family_weight_le_card_mul (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := abs_projective_weight_sub_le (N := N) m μ fun w => nonvanishing_on_closed_ball_of_frequently w m μ hμ
    rw [← h_arg_1200] at this
    linarith [neg_abs_le ((projective_family_weight N (a - c) m μ : ℝ) - projective_family_weight N (a' - c') m μ)]
  have h_loc_6306 := scaled_diagonal_le_pairing S hφ hE hF t hZ'
  have hy : matrix_family_bilinear_form x ((N.card : ℝ≥0) • y₀) = k * t * matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 L Z')) y₀ := by
    rw [h_arg_1444, bilinear_form_smul_invariant, NNReal.coe_natCast, ← h_arg_1200]; ring
  have valuation_condition_of_analytic_hypotheses : 1 ≤ k - 2 := by linarith
  have intertwine_transformed_operator : 1 - 2 * e = e * (k - 2) := by linarith [h_le_7055]
  have h_loc_9582 : 3 * t * projective_profile_pairing p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', intertwine_transformed_operator]; field_simp
  have height_ratio_le : 3 * t * projective_profile_pairing p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * projective_profile_pairing p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (projective_profile_pairing p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (projective_profile_pairing p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [h_le_1694]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have spe_100 : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) valuation_condition_of_analytic_hypotheses
    linarith
  have h_le_2635 : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ h_le_1694
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [h_arg_4588]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) h_le_8644
      linarith
    linarith
  have h_loc_15585 : D' = 2 * n * k * Λ * δ := by rw [h_arg_4588]; ring
  have h_loc_4573 : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left h_le_2635 h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have h_loc_16987 : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [h_loc_15585]; ring)
  have h_le_4202 : 0 ≤ t * e * S0 := by positivity
  have h_le_1582 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left h_le_7806 he0
    linarith
  have hA1 : t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N a c) ≤ t * (paired_integrals_eq_diagonal p n φ + WeightedIrreducibilityBounds + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [h_loc_23442, h_loc_17351]) exc_101
  rw [← h_arg_1444] at h_loc_6306
  linarith [h_loc_11782, h_loc_6306, hy, h_mem_2263, h_mem_1204, height_ratio_le, h_loc_9582, h_loc_4573, h_loc_16987, h_le_1582, h_le_4202, hA1]


end com_125.PrimeIntegrability_2
