module
public import P.ProjectiveResidueFormBound_M04298
public import P.BoundedProjectiveResidueWeight_M44331
public import P.LocalWeightEqMulOfRankEq_M86220
public import P.HomogeneousIdealVanishesSmul_M26364

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.PrimeMeasure_15

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def theta_residue_extension (S : DerivationEmbeddingInvariance D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) : scalar_extension_condition_1 p W.M :=
  prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def weighted_set_profile (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * recursive_weight_bound (U i) μ

def piecewise_weighted_profile (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), weighted_set_profile U γ m μ


private theorem projective_level_comparison {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ ima_100 p)
    (h_mem_903 : U' ⊆ ima_100 p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (eva_108 : m ≠ m' ∨ pri_101 p (recursive_weight_bound U) (recursive_weight_bound U') = 0)
    (s : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (projective_residue_weight S n (interval_weight_sequence U m (N'.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (projective_residue_weight S n (interval_weight_sequence U' m' (N'.card : ℝ≥0)⁻¹) (scale_weight_1 U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      matrix_family_bilinear_form (theta_scalar_extension S n N' U m E₁ E₂) (theta_scalar_extension S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_arg_3884
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_loc_1336 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_4782 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_arg_3884, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_1798 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_4782]; exact inv_anti₀ (by norm_num) h_loc_1336
  have congruent_one_pow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_loc_7603 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right congruent_one_pow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ ima_100 p, pri_103 j (recursive_weight_bound V) i μ ≤ pri_103 (j + 1) (recursive_weight_bound V) i μ := by
    intro V j i μ _
    unfold pri_103
    split_ifs <;> first | omega | simp
  have h_le_3715 := PrimeMeasure_15.projection_bound_of_measurable hU hUI (show m + 1 ≤ n by omega)
  have bra_100 := PrimeMeasure_15.projection_bound_of_measurable hU hUI hm.le
  have h_loc_22992 := PrimeMeasure_15.projection_bound_of_measurable hU' h_mem_903 (show m' + 1 ≤ n by omega)
  have h_mem_1429 := PrimeMeasure_15.projection_bound_of_measurable hU' h_mem_903 hm'.le
  rw [modular_estimate_of_domination S (interval_weight_sequence_bound hU hUI hm) (interval_weight_sequence_bound hU' h_mem_903 hm') (scale_weight_bound hU hUI hm congruent_one_pow)
    (scale_weight_bound hU' h_mem_903 hm' congruent_one_pow) (fun i μ _ => scale_weight_le_interval_weight h_loc_7603 i μ)
    (fun i μ _ => scale_weight_le_interval_weight h_loc_7603 i μ) hE s]
  simp only [theta_scalar_extension]
  rw [bilinear_form_smul_invariant]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairing_projective_scalar_extension N' _ _) (by positivity))
  rw [sum_sum_diagonal_off_diagonal N' _ (sum_100 p n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 (m' + 1) (recursive_weight_bound U')) +
      sum_100 p n (pri_103 m (recursive_weight_bound U)) (pri_103 m' (recursive_weight_bound U')))
    (sum_100 p n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m' (recursive_weight_bound U')) + sum_100 p n (pri_103 m (recursive_weight_bound U)) (pri_103 (m' + 1) (recursive_weight_bound U')))
    (fun v _ => modular_estimate_of_domination S h_le_3715 h_loc_22992 bra_100 h_mem_1429 (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => uniformized_weight_comparison S h_le_3715 h_loc_22992 bra_100 h_mem_1429 (hle U m) (hle U' m') hE hvw)]
  simp only [interval_weight_complement_apply, interval_weight_sequence_apply, prime_component_projection_apply, pairing_rescale, local_measure_tendsto_zero hUI, local_measure_tendsto_zero h_mem_903]
  rcases eva_108 with eva_108 | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub congruent_one_pow, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [h_le_4782] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U')) * hs
  · rw [hP]
    simp

private theorem projective_profile_estimate_1 (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : nonnegative_function_family_bound n φ) (s : OnePoint (ZMod p)) :
    matrix_family_bilinear_form (projective_residue_weight S n φ φ E₁ E₂ s) (projective_residue_weight S n (interval_weight_sequence U m (N'.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (theta_scalar_extension S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_arg_3884
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_loc_1336 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_4782 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_arg_3884, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_1798 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_4782]; exact inv_anti₀ (by norm_num) h_loc_1336
  have congruent_one_pow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_loc_7603 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right congruent_one_pow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have h_le_3715 := PrimeMeasure_15.projection_bound_of_measurable hU hUI (show m + 1 ≤ n by omega)
  have bra_100 := PrimeMeasure_15.projection_bound_of_measurable hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ ima_100 p, pri_103 m (recursive_weight_bound U) i μ ≤ pri_103 (m + 1) (recursive_weight_bound U) i μ := by
    intro i μ _
    unfold pri_103
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (projective_residue_form_bound S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', matrix_family_bilinear_form (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ w) =
        sum_100 p n φ (pri_103 (m + 1) (recursive_weight_bound U)) + sum_100 p n φ (pri_103 m (recursive_weight_bound U)) := by
    intro w _
    rw [← projective_residue_weight_diag S hφ hE w]
    exact modular_estimate_of_domination S hφ h_le_3715 hφ bra_100 (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    modular_estimate_of_domination S hφ (interval_weight_sequence_bound hU hUI hm) hφ (scale_weight_bound hU hUI hm congruent_one_pow) (fun _ _ _ => le_rfl)
      (fun i μ _ => scale_weight_le_interval_weight h_loc_7603 i μ) hE s]
  simp only [interval_weight_complement_apply, interval_weight_sequence_apply, prime_component_projection_apply, pairing_scaled_family_sum, local_measure_tendsto_zero hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub congruent_one_pow, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem sum_piecewise_eq_tail_add (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem sum_interval_weights {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • interval_weight_sequence (U q.2) q.1 ε) + φ =
      fun m μ => piecewise_weighted_profile n U γ φ m μ + weighted_set_profile U γ m μ - ε * weighted_set_profile U γ m μ := by
  funext j μ
  have hτ : n ≤ j → weighted_set_profile U γ j μ = 0 := fun h => by simp [weighted_set_profile, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * interval_weight_sequence (U i) m ε j μ =
      if j < m then weighted_set_profile U γ m μ else if j = m then (1 - ε) * weighted_set_profile U γ m μ else 0 := by
    intro m
    unfold interval_weight_sequence weighted_set_profile
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_piecewise_eq_tail_add j _ hτ, tsub_mul, one_mul]
  simp only [piecewise_weighted_profile]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem sum_scale_weights {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • scale_weight_1 (U q.2) q.1 ε) + φ =
      fun m μ => piecewise_weighted_profile n U γ φ m μ + ε * weighted_set_profile U γ m μ := by
  funext j μ
  have hτ : n ≤ j → weighted_set_profile U γ j μ = 0 := fun h => by simp [weighted_set_profile, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * scale_weight_1 (U i) m ε j μ =
      if j < m then weighted_set_profile U γ m μ else if j = m then ε * weighted_set_profile U γ m μ else 0 := by
    intro m
    unfold scale_weight_1 weighted_set_profile
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_piecewise_eq_tail_add j _ hτ]
  simp only [piecewise_weighted_profile]
  ring

theorem disjoint_family_estimate (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {U : ι → Set ℝ} (h_loc_6669 : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ ima_100 p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : nonnegative_function_family_bound n φ) :
    (theta_residue_extension S n N' U γ φ E₁ E₂).transcendental_parameter_condition ∧ (∀ s', bou_100 (exi_114 E₁ E₂) ((theta_residue_extension S n N' U γ φ E₁ E₂).exi_113 s')) ∧
      (∀ s : OnePoint (ZMod p), (theta_residue_extension S n N' U γ φ E₁ E₂).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
        projective_residue_weight S n (fun m μ => piecewise_weighted_profile n U γ φ m μ + weighted_set_profile U γ m μ - (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ)
          (fun m μ => piecewise_weighted_profile n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * weighted_set_profile U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (padic_matrix_set_transform p))) (z : OnePoint (padic_matrix_set_transform p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * TranscendentalParameter.PolynomialGrowthFiltration N z (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂)) +
            TranscendentalParameter.PolynomialGrowthFiltration N z (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p) (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          TranscendentalParameter.PolynomialGrowthFiltration N z (theta_residue_extension S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_arg_3884
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_loc_1336 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_4782 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_arg_3884, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_1798 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_4782]; exact inv_anti₀ (by norm_num) h_loc_1336
  have congruent_one_pow : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_loc_7603 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right congruent_one_pow]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → scalar_extension_condition_1 p W.M, ξ = fun q => γ q.1 q.2 • theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : scalar_extension_condition_1 p W.M,
      c₀ = TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (projective_residue_weight S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have h_mem_584 : ∀ q, ξ q = γ q.1 q.2 • theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : theta_residue_extension S n N' U γ φ E₁ E₂ = prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have h_loc_17958 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).transcendental_parameter_condition := fun q hq => by
    rw [h_mem_584]
    exact (theta_scalar_extension_condition S hW (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) hk hE).smul _
  have h_loc_17899 : c₀.transcendental_parameter_condition := by
    rw [hc₀]
    exact weighted_order_bound.frobenius_transcendence_condition _
  have h_finite_41 : (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ).transcendental_parameter_condition := (exists_subset_with_growth_bound _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ h_finite_41.box h_loc_17899, ?_, ?_, ?_⟩
  · intro s' g hg
    have h_cont_63 : ∀ y : W.M.F, Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit) y = g • y := fun y => rfl
    have h_loc_11649 : TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [rank_bound_of_infinite_field, exists_rank_subobject]
      congr 1
      · refine PrimeAverages.finset_sum_character_congr_1 fun q hq => ?_
        rw [h_mem_584, theta_scalar_extension, projective_scalar_extension, homogeneous_ideal_vanishes_smul, homogeneous_ideal_vanishes_smul, ← measure_hom_scalar_extension]
        have hz : (fun v => Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit)
            (projective_residue_weight S n (pri_103 (q.1 + 1) (recursive_weight_bound (U q.2))) (pri_103 q.1 (recursive_weight_bound (U q.2))) E₁ E₂
              (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) =
            fun v => projective_residue_weight S n (pri_103 (q.1 + 1) (recursive_weight_bound (U q.2))) (pri_103 q.1 (recursive_weight_bound (U q.2))) E₁ E₂
              (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) := by
          funext v
          rw [h_cont_63]
          exact PrimeMoments.bou_100.bounded_projective_residue_weight S (PrimeMeasure_15.projection_bound_of_measurable (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq))
            (PrimeMeasure_15.projection_bound_of_measurable (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq).le) hE _ g hg
        rw [hz]
      · refine TranscendentalParameter.ext_of_fiber_eq _ _ fun t => ?_
        rw [TranscendentalParameter.hom_apply_fiber, hc₀, TranscendentalParameter.recover_lattice_coordinate, h_cont_63]
        exact PrimeMoments.bou_100.bounded_projective_residue_weight S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).exi_113 s' =
        Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit) ((prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).exi_113 s') :=
          (h_cont_63 _).symm
      _ = (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).exi_113 s' :=
          (TranscendentalParameter.hom_apply_fiber _ _ _ _).symm
      _ = (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).exi_113 s' := by rw [h_loc_11649]
  · intro s
    obtain ⟨ℒ, h_arg_13434, hmem⟩ := projective_residue_weight_mem S hE s
    have h_loc_24806 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), nonnegative_function_family_bound n (interval_weight_sequence (U q.2) q.1 ε) :=
      fun q hq => interval_weight_sequence_bound (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq)
    have h_ne_zero_828 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), nonnegative_function_family_bound n (scale_weight_1 (U q.2) q.1 ε) :=
      fun q hq => scale_weight_bound (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) congruent_one_pow
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
        γ q.1 q.2 • projective_residue_weight S n (interval_weight_sequence (U q.2) q.1 ε) (scale_weight_1 (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [h_mem_584, TranscendentalParameter.polynomial_criterion_smul, finite_fibre_representative_estimate S hW (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) hk hE s]
    have h_mem_1720 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • projective_residue_weight S n (interval_weight_sequence (U q.2) q.1 ε) (scale_weight_1 (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => h_arg_13434.smul _ _ (hmem _ _ (h_loc_24806 q hq) (h_ne_zero_828 q hq))
    have hB : (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) =
        prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • projective_residue_weight S n (interval_weight_sequence (U q.2) q.1 ε) (scale_weight_1 (U q.2) q.1 ε) E₁ E₂ s := by
      rw [fiber_distance_le _ ξ _ ⟨ℒ, h_arg_13434, fun q hq => (hfq q hq).symm ▸ h_mem_1720 q hq⟩ ?_]
      · exact PrimeAverages.finset_sum_character_congr_1 hfq
      · intro q hq q' hq' eva_108
        rw [hfq q hq, hfq q' hq', h_mem_584, h_mem_584, bilinear_form_smul_invariant, bilinear_form_smul_invariant]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine projective_level_comparison S hk hE (h_loc_6669 q.2) (h_loc_6669 q'.2) (hUI q.2) (hUI q'.2) (h_loc_17958 q hq) (h_loc_17958 q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (pairing_disjoint_eq_zero (pairwise_disjoint_1 fun h => eva_108 (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) = projective_residue_weight S n φ φ E₁ E₂ s := by
      rw [hc₀, TranscendentalParameter.recover_lattice_coordinate, projective_residue_weight_diag S hφ hE s]
    have h_exists_120 : matrix_family_bilinear_form ((prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ).exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s))
        (c₀.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, matrix_family_pairing_comm, PrimeAverages.polar_family_comparison_1 h_arg_13434 (hmem _ _ hφ hφ) h_mem_1720,
        matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (bilinear_form_le_sum_form c₀ _ ξ)
      rw [h_mem_584, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, hc₀]
      exact mul_le_mul_of_nonneg_left (projective_profile_estimate_1 S hW hk hE (h_loc_6669 q.2) (hUI q.2) (h_loc_17958 q hq) hφ s)
        (by positivity)
    rw [hsum, TranscendentalParameter.fiber_add _ _ _ h_exists_120, hB, hr, sum_projective_weights S hE s _ _ _ _ h_loc_24806 h_ne_zero_828,
      ← projective_residue_weight_add S (nonnegative_family_bound_sum_1 _ fun q hq => family_bound_smul_of_le (h_loc_24806 q hq) _) hφ
        (nonnegative_family_bound_sum_1 _ fun q hq => family_bound_smul_of_le (h_ne_zero_828 q hq) _) hφ hE s,
      sum_interval_weights hγ φ congruent_one_pow, sum_scale_weights hγ φ]
  · intro N z
    have h1 := (exists_subset_with_growth_bound _ ξ hfin N z).2
    have h2 := TranscendentalParameter.growth_superadditive_of_sum N z h_finite_41 h_loc_17899
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), TranscendentalParameter.PolynomialGrowthFiltration N z (ξ q) =
        (γ q.1 q.2 : ℝ) * TranscendentalParameter.PolynomialGrowthFiltration N z (theta_scalar_extension S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [h_mem_584]
      exact TranscendentalParameter.polynomial_growth_smul N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end com_125.Cone
