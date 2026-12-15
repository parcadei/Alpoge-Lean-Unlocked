module

public import P.AlgebraicRelationOfCofiniteSpecializat_M82466
import P.AlgebraicRelationOfCofiniteSpecializat_M24748

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace IterateGrowthBounds
theorem exists_continuous_orbit_weight (s : OnePoint K) (z : M.F) : ∃ c : IterateGrowthBounds Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.backward_orbit_weight_1 Λ f s z) ∧
      ∀ x y, c x - c y ≤ isi_100 z * √(Con_101.is_term_conditional_prod x y) :=
  ExtendedRealBounds.exists_pointwise_iterate_bound s z
def estimate_of_single_depth_weight (s : OnePoint K) (z : M.F) : IterateGrowthBounds Λ M → ℝ := (exists_continuous_orbit_weight s z).choose
theorem single_depth_weight_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    estimate_of_single_depth_weight s z (gen Λ f 𝔟 h) = 𝔟.backward_orbit_weight_1 Λ f s z :=
  (exists_continuous_orbit_weight s z).choose_spec.1 ..
theorem weight_sub_le_bilinear (s : OnePoint K) (z : M.F) (x y : IterateGrowthBounds Λ M) :
    estimate_of_single_depth_weight s z x - estimate_of_single_depth_weight s z y ≤ isi_100 z * √(Con_101.is_term_conditional_prod x y) :=
  (exists_continuous_orbit_weight s z).choose_spec.2 ..
private theorem iterate_weight_estimate (s) (z : M.F) : ExtendedRealBounds.pointwise_iterate_bound s z (estimate_of_single_depth_weight (Λ := Λ) s z) :=
  (exists_continuous_orbit_weight s z).choose_spec
theorem generator_bound_le_div (f : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    coefficient_bound_of_algebraic_independence (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f) :=
  ExtendedRealBounds.generator_bound_le_div ..
theorem coefficient_bound_eq_zero (S : M.Sub Unit) : coefficient_bound_of_algebraic_independence (algebraic_relation_of_cofinite_specializations Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [ExtendedRealBounds.specialization_eq_const_model]
  exact (ExtendedRealBounds.generator_bound_le_div ..).trans (by simp [(SaturatedSiegelFamilyData.const_condition_and_bound S).2])
theorem bound_of_tendsto (x : ℕ → IterateGrowthBounds Λ M) (y : IterateGrowthBounds Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i => Con_101.is_term_conditional_prod (x i) y) atTop (𝓝 0))
    (hc : ∀ i, coefficient_bound_of_algebraic_independence (x i) ≤ c) : coefficient_bound_of_algebraic_independence y ≤ c :=
  ExtendedRealBounds.bound_of_tendsto _ _ _ h hc
theorem integral_polynomial_extension_lemma (x : IterateGrowthBounds Λ M) (h : coefficient_bound_of_algebraic_independence x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, SquareCornerBounds Λ x.1 f 𝔟 ε ∧ 𝔟.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ (coefficient_bound_of_algebraic_independence x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((ExtendedRealBounds.integral_polynomial_extension_lemma x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (ExtendedRealBounds.generator_bound_iff_product_le hc).2 hd, hq⟩
theorem coefficient_bound_add_le (x y : IterateGrowthBounds Λ M) : coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) ≤ coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y :=
  ExtendedRealBounds.coefficient_bound_add_le ..
theorem drop (x y : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) (T : Finset (OnePoint K)) :
    coefficient_bound_of_algebraic_independence (x ⊔ y) + coefficient_bound_of_algebraic_independence (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤
      coefficient_bound_of_algebraic_independence x + coefficient_bound_of_algebraic_independence y :=
  ExtendedRealBounds.drop ..
theorem single_depth_eq_pairing (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    estimate_of_single_depth_weight s z (algebraic_relation_of_cofinite_specializations Λ S) = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z :=
  (iterate_weight_estimate s z).algebraic_relation_of_cofinite_specializations S
theorem scaled_depth_weight_lower_bound (s : OnePoint K) (x : IterateGrowthBounds Λ M) : estimate_of_single_depth_weight s (0 : M.F) x = 0 :=
  (iterate_weight_estimate s 0).exists_bounded_local_ideal_expansion x
theorem depth_weight_translate (s : OnePoint K) (z : M.F) (a : ℝ) (x : IterateGrowthBounds Λ M) :
    estimate_of_single_depth_weight s (z.represents_ultralimit_scalar_action a) x = estimate_of_single_depth_weight s z x + a * val x :=
  (iterate_weight_estimate s z).represents_ultralimit_scalar_action (iterate_weight_estimate s (z.represents_ultralimit_scalar_action a)) x
theorem depth_weight_difference_le (s : OnePoint K) {x y : IterateGrowthBounds Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    estimate_of_single_depth_weight s z x - estimate_of_single_depth_weight s z y ≤ estimate_of_single_depth_weight s z' x - estimate_of_single_depth_weight s z' y :=
  (iterate_weight_estimate s z).increment_le_of_step_le (iterate_weight_estimate s z') h hz
theorem bilinear_form_eval_step (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : IterateGrowthBounds (ThresholdIndexedPath.tendsto_of_flat_valuation_transfer K) M) : estimate_of_single_depth_weight s z x = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.1 s)) z :=
  (iterate_weight_estimate s z).eq_pairing_of_step_bounds h₀ h₁ x
end IterateGrowthBounds
end weighted_atlas_transform
end Ari_102
