module
public import P.UniformizationOfBasisImages_M73033
public import P.ProjectiveLineMapCondition_M33943
public import P.DisjointFamilyEstimate_M10878
public import P.ProjectiveResidueFormBound_M04298
public import P.ThetaIntervalEstimate_M67300
public import P.InterlacedProfileEstimate_M26377
public import P.HomogeneousFormBound_M62594

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem family_bound_add_1 (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨harnack_imaginary_part, ⟨A, hA⟩, analytic_germ_condition_holds, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, h_mem_2364, h_loc_15306⟩ := hb
  refine ⟨fun m => (harnack_imaginary_part m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (analytic_germ_condition_holds m μ) (h_mem_2364 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, h_loc_15306 m hm, add_zero]

theorem residue_distance_sq (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (projective_residue_weight S n a c E₁ E₂ v) (projective_residue_weight S n b e E₁ E₂ v) ^ 2 = subspace_comparison p n a b + subspace_comparison p n c e := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  have h1 := siegel_uniformization_1.exists_level_three_translate hl
  have h2 := siegel_uniformization_1.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) => ((S.cone_additive_and_bounded h1).2 _ (cone_of_nonnegative_family S (E := projective_linear_combination E₁ E₂ v) hx)).2
  have exists_map_of_commuting_action := fun {x : ℕ → ℝ → ℝ≥0} (hx : nonnegative_function_family_bound n x) => ((S.cone_additive_and_bounded h2).2 _ (cone_of_nonnegative_family S (E := projective_cases E₁ E₂ v) hx)).2
  have hsum : mem_polar_cone_1 (sum_filtration_increments S n a (projective_linear_combination E₁ E₂ v) ⊞₂ sum_filtration_increments S n b (projective_linear_combination E₁ E₂ v)) := by
    rw [← add_head_shift S ha hb h1]
    exact (equivariant_sum_filtration_increments S (family_bound_add_1 ha hb)).preserved_under_nonneg_shift _ h1
  obtain ⟨hd, -, -⟩ := polar_cone_of_indep (siegel_uniformization_1.alg_100 hl) ((equivariant_sum_filtration_increments S ha).preserved_under_nonneg_shift _ h1) ((equivariant_sum_filtration_increments S hb).preserved_under_nonneg_shift _ h1) hsum
    (fx ha) (fx hb) (exists_map_of_commuting_action hc) (exists_map_of_commuting_action he)
  simp only [projective_residue_weight, scaled_pair_sum]
  rw [hd, dist_sq_filtration_sums S ha hb h1, dist_sq_filtration_sums S hc he h2]

end com_125.Cone.PrimeIntegrals_2
