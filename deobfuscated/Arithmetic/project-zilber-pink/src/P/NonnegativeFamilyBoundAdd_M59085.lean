module
public import P.AggregateProfileBound_M90746
public import P.SumFiltrationIncrementsCongr_M91076
import P.FinsetSumCharacterCongr_M50030
import P.EventuallyNormSubFderivLeSecondVariabl_M49789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.FixedPairDecomposition
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def projective_residue_coordinates (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : characteristic_locus → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![projective_linear_combination E₁ E₂ s, projective_cases E₁ E₂ s] α ω

theorem uniformization_residue (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) : siegel_uniformization_1 (projective_residue_coordinates E₁ E₂ s) :=
  uniformization_pair_of_ne.2 (uniformization_projective_transform hE s).1

theorem siegel_observable_relation (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    observable_relation (projective_residue_coordinates E₁ E₂ s) (exi_114 E₁ E₂) := by
  intro ω ω' h
  have h' := (uniformization_projective_transform (p := p) hE s).2.1 ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem homogeneous_pair_evaluation (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    projective_residue_weight S n a c E₁ E₂ s = homogeneous_mem_span_of_degree_gt S n ![a, c] (projective_residue_coordinates E₁ E₂ s) := by
  rw [homogeneous_mem_span_of_degree_gt, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]
  rfl

theorem nonnegative_family_bound_pair (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) : ∀ α, nonnegative_function_family_bound n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem residue_weight_mem (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    mem_polar_cone_1 (projective_residue_weight S n a c E₁ E₂ s) ∧ bou_100 (exi_114 E₁ E₂) (projective_residue_weight S n a c E₁ E₂ s) := by
  rw [homogeneous_pair_evaluation]
  exact ⟨(equivariant_of_nonnegative_bounds S (nonnegative_family_bound_pair ha hc)).preserved_under_nonneg_shift _ (uniformization_residue hE s),
    (bounded_parameter_of_uniform S (nonnegative_family_bound_pair ha hc) (uniformization_residue hE s)).mono (siegel_observable_relation hE s)⟩

omit [W.IsDense] in
theorem nonnegative_family_bound_add_3 {b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, directional_valuation_bounds, az⟩ := ha
  obtain ⟨bounded_rename_monomial_mul_var, ⟨B, hB⟩, bounded_aeval_int, exists_common_pullback_ring⟩ := hb
  refine ⟨fun m => (am m).add (bounded_rename_monomial_mul_var m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (directional_valuation_bounds m μ) (bounded_aeval_int m μ), fun m hm => ?_⟩
  simp [az m hm, exists_common_pullback_ring m hm]

omit [W.IsDense] in
theorem bilinear_self_eq_norm_sq (x : W.M.F) : matrix_family_bilinear_form x x = isi_100 x ^ 2 := by
  simp [matrix_family_bilinear_form]

theorem residue_distance_sq (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (ha' : nonnegative_function_family_bound n a') (hc' : nonnegative_function_family_bound n c')
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (projective_residue_weight S n a c E₁ E₂ s) (projective_residue_weight S n a' c' E₁ E₂ s) ^ 2 = subspace_comparison p n a a' + subspace_comparison p n c c' := by
  rw [homogeneous_pair_evaluation, homogeneous_pair_evaluation,
    squared_distance_eq_sum S (nonnegative_family_bound_pair ha hc) (nonnegative_family_bound_pair ha' hc') (uniformization_residue hE s), Fin.sum_univ_two]
  rfl

theorem quadratic_form_add_of_orthogonal (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 (projective_residue_weight S n a c E₁ E₂ s) ^ 2 = sum_100 p n a a + sum_100 p n c c := by
  rw [← bilinear_self_eq_norm_sq, homogeneous_pair_evaluation, bilinear_form_eq_sum S (nonnegative_family_bound_pair ha hc) (nonnegative_family_bound_pair ha hc) (uniformization_residue hE s),
    Fin.sum_univ_two]
  rfl

theorem projective_residue_weight_smul_1 (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (t : ℝ≥0) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (s : OnePoint (ZMod p)) : projective_residue_weight S n (t • a) (t • c) E₁ E₂ s = t • projective_residue_weight S n a c E₁ E₂ s := by
  rw [homogeneous_pair_evaluation, homogeneous_pair_evaluation, ← weighted_span_nnreal_smul S (nonnegative_family_bound_pair ha hc) t (uniformization_residue hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem projective_residue_weight_congr_1 (ha : ∀ i, ∀ μ ∈ ima_100 p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ ima_100 p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : projective_residue_weight S n a c E₁ E₂ s = projective_residue_weight S n a' c' E₁ E₂ s := by
  unfold projective_residue_weight
  rw [sum_filtration_increments_congr_1 S ha, sum_filtration_increments_congr_1 S hc]

end com_125.Cone.FixedPairDecomposition
