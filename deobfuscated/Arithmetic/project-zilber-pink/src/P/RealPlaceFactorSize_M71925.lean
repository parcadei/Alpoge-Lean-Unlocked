module

public import P.ProjectiveWeightedValue_M69870
public import P.ProjectiveLineMapCondition_M33943
public import P.ProjectiveFamilyPointBound_M48105
public import P.UniformizationRowSum_M01645
public import P.SiegelUniformizationRowAdd_M09271
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.ResidueIntegration_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem real_place_factor_size {M : Fin_101.{0} (padic_matrix_set_transform p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : isi_100 (real_place_factor p N z r) = isi_100 (Cone.projective_scalar_extension N z) := by
  unfold real_place_factor Cone.projective_scalar_extension
  rw [finite_modification_invariant p _ _ (exists_intermediate_field_with_indep_generators p r)]


open Classical in
theorem small_parameter_matrix_bound (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix) (h_le_3142 : 0 ≤ pair_indexed_matrix)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω)
    (h_loc_129 : siegel_uniformization_1 fun ω α => E'' α ω)
    (h_loc_20222 : ∀ (s : ZMod (p ^ n)) α, thi_100 (fun ω => row_transvection E none (some (.inr j)) s α ω ≠
      row_transvection E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : isi_100 u ≤ 2 * pair_indexed_matrix * T) :
    isi_100 (Cone.projective_scalar_extension N' (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      isi_100 (Cone.projective_scalar_extension N' (Function.update (projective_weighted_value (residue_pair_measure_1 S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * pair_indexed_matrix ^ 2 * T ^ 2 * exists_uniform_approximation_exponent (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := exists_uniform_approximation_exponent ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have h_le_170 : 0 ≤ φ := Real.sqrt_nonneg _
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_1054 : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b α 0 μ ≤ pair_indexed_matrix.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h_le_3142]; exact weight_le α 0 μ
  have h_loc_11946 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * exists_uniform_approximation_exponent ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left adj_101]; nlinarith
    have h2 : exists_uniform_approximation_exponent ε (n * Real.log p) ≤ φ := by
      simp only [hφ, exists_uniform_approximation_exponent]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) adj_101
  have hdist : ∀ s : ℤ, dist (residue_pair_measure_1 S n b E none (some (.inr j)) s) (residue_pair_measure_1 S n b E'' none (some (.inr j)) s) ≤
      4 * pair_indexed_matrix * T * φ := by
    intro s
    have := uniform_residue_family_estimate S b hb h_loc_1054 (i := none) (j := some (.inr j)) (by simp) hE h_loc_129 hε0 (by linarith) h_loc_20222 s
    rw [Real.coe_toNNReal _ h_le_3142] at this
    calc _ ≤ _ := this
      _ ≤ 4 * pair_indexed_matrix * (T * φ) := by gcongr
      _ = _ := by ring
  have h_loc_6445 : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)), (siegel_uniformization_1 fun ω α => E₀ α ω) → ∀ s : ℤ,
      isi_100 (residue_pair_measure_1 S n b E₀ none (some (.inr j)) s) ≤ pair_indexed_matrix * T := by
    intro E₀ h_loc_16118 s
    have hu := siegel_uniformization_row_add (i := none) (j := some (.inr j)) (by simp) h_loc_16118 (s : ZMod (p ^ n))
    have := Cone.uniform_family_integral_bound S hb h_loc_1054 hu
    rw [Real.coe_toNNReal _ h_le_3142] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ h_le_3142)
    rw [Real.sqrt_le_left adj_101]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) adj_101
    nlinarith
  set z := Function.update (projective_weighted_value (residue_pair_measure_1 S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set h_loc_21597 := Function.update (projective_weighted_value (residue_pair_measure_1 S n b E'' none (some (.inr j)))) OnePoint.infty u with h_loc_12379
  have h_diff_64 : ∀ v, dist (z v) (h_loc_21597 v) ≤ 4 * pair_indexed_matrix * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, h_loc_12379]; positivity
    | coe w =>
      simp only [hz, h_loc_12379, Function.update_of_ne (OnePoint.coe_ne_infty w), projective_weighted_value]
      exact hdist _
  have hme_111 : ∀ v, isi_100 (z v) + isi_100 (h_loc_21597 v) ≤ 4 * pair_indexed_matrix * T := by
    intro v
    cases v with
    | infty => simp [hz, h_loc_12379]; linarith
    | coe w =>
      simp only [hz, h_loc_12379, Function.update_of_ne (OnePoint.coe_ne_infty w), projective_weighted_value]
      change isi_100 (residue_pair_measure_1 S n b E none (some (.inr j)) (w.val : ℤ)) +
        isi_100 (residue_pair_measure_1 S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := h_loc_6445 E hE (w.val : ℤ)
      have := h_loc_6445 E'' h_loc_129 (w.val : ℤ)
      have : 0 ≤ pair_indexed_matrix * T := mul_nonneg h_le_3142 adj_101
      linarith
  have key := real_place_factor_sq_sub_le N' z h_loc_21597 OnePoint.infty
  rw [real_place_factor_size, real_place_factor_size] at key
  have hs1 : ∑ v ∈ N', dist (z v) (h_loc_21597 v) ≤ N'.card * (4 * pair_indexed_matrix * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => h_diff_64 v
  have det_eq_weight_two_minor : ∑ v ∈ N', (isi_100 (z v) + isi_100 (h_loc_21597 v)) ≤ N'.card * (4 * pair_indexed_matrix * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hme_111 v
  have h_le_5896 : 0 ≤ ∑ v ∈ N', dist (z v) (h_loc_21597 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have height_bound_prod := mul_le_mul hs1 det_eq_weight_two_minor (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [height_bound_prod, key]

open Classical in
theorem projective_excluded_point_bound {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : characteristic_locus → Γ₁} {R : characteristic_locus → Γ} {Z₀ : characteristic_locus → Θ}
    (hT : Loc T) (h_loc_7275 : siegel_uniformization_1 R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, bou_100 Z₀ (z v))
    (h_le_5885 : observable_relation T Z₀) (t : ℝ≥0) :
    isi_100 (Cone.projective_scalar_extension (insert w N) (Function.update z w (t • witt_lift_matrix_condition W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      isi_100 (Cone.projective_scalar_extension (insert w N) (Function.update z w (t • witt_lift_matrix_condition W (exi_114 T R)))) ^ 2 := by
  rw [← real_place_factor_size _ _ w, ← real_place_factor_size _ _ w]
  unfold real_place_factor
  have h_le_5601 : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w ∉ N.map (exists_intermediate_field_with_indep_generators p) := by rw [Finset.mem_map']; exact hw
  have h_loc_19603 : ∀ v ∈ N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p), bou_100 Z₀ (z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) := by
    intro v wed_100
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 wed_100
    rw [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]; exact hfix v' hv'
  have key := projective_family_point_bound p (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))
    h_le_5601 hT h_loc_7275 hi h_loc_19603 h_le_5885 t (exists_intermediate_field_with_indep_generators p w)
  have is_unit_of_matrix_base_change : (insert w N).map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) = insert (exists_intermediate_field_with_indep_generators p w) (N.map (exists_intermediate_field_with_indep_generators p)) := Finset.map_insert _ w N
  have outside_exceptional_primes : ∀ u : W.M.F, ∀ v ∈ insert (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p w) (N.map (exists_intermediate_field_with_indep_generators p)),
      Function.update z w u (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v) =
        Function.update (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) (exists_intermediate_field_with_indep_generators p w) u v := by
    intro u v wed_100
    rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
    · simp [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 wed_100
      have eva_108 : v' ≠ w := by rintro rfl; exact hw hv'
      rw [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift, Function.update_of_ne eva_108, Function.update_of_ne, ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
      exact fun h => eva_108 ((exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective h)
  rw [is_unit_of_matrix_base_change, finite_point_modification_congr p _ _ _ _ (outside_exceptional_primes _), finite_point_modification_congr p _ _ _ _ (outside_exceptional_primes _), ← key]
  rw [(independent_sum_and_orthogonality (W := W) hTR).1, smul_metric_cone_box]

end com_125.ResidueIntegration_4
