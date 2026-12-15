module

public import P.NumberFieldCoordinateConditions_M72701

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialIntegrals_3

omit [Infinite K] in
theorem integrable_step_sub_indicator_2 (c : FixedPairDecomposition M) (χ : SaturatedSiegelFamilyData M → ℝ) (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedSiegelFamilyData.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_sub_step c.anti c.fin (fun a ha => (model_le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_step_coefficient (c : FixedPairDecomposition M) : Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence := by
  simpa [(SaturatedSiegelFamilyData.const_condition_and_bound _).2] using integrable_step_sub_indicator_2 c SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound _).2

def fixed_pair_of_finite_monotone (y : TranscendentalParameter Λ M) (fin : (range y.step).Finite) (F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).polynomial_measure_principle) (top : F ⊤ = SaturatedSiegelFamilyData.const ⊤) (bot : F ⊥ = SaturatedSiegelFamilyData.const ⊥) : FixedPairDecomposition M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := Mri_100.exists_left_step_eq fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem generator_eq_specialization_relation {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {S : M.Sub Unit} (e : 𝔟 = SaturatedSiegelFamilyData.const S) (h : 𝔟.polynomial_measure_principle) :
    IterateGrowthBounds.gen Λ f 𝔟 h = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S := by
  subst e; exact Subtype.ext (generate_constant_model f S h)

theorem eventually_weierstrass_equation {y : TranscendentalParameter Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist y (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ y.coefficient_bound_of_algebraic_independence + ε := by
  obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [exists_monotone_window_with_bound fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := fixed_pair_of_finite_monotone y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : Mri_100.BoundedFiltration (c.backward_orbit_parameter Λ f) R :=
    ⟨fun a ha => (generator_eq_specialization_relation ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans IterateGrowthBounds.map_top_unit,
      fun a ha => (generator_eq_specialization_relation ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans IterateGrowthBounds.relation_bot_eq_bot⟩
  have mab_100 : ∀ a, is_term_conditional_prod (y.step a) ((c.backward_orbit_parameter Λ f).step a) ≤ δ := fun a => (good _ (mem a)).mab_100
  refine ⟨c, (Mri_100.dist_le_of_near_nonneg_pairing R.coe_nonneg hR hc (fun a => (rel_le_controlled_product _ _).trans (mab_100 a))
    fun a => (rel_le_controlled_product _ _).trans ((controlled_product_with_indicator_comm _ _).trans_le (mab_100 a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have exists_large_parameter_threshold : ∫ a, ((c.step a).coefficient_bound_of_algebraic_independence / Λ.Q f - (y.step a).coefficient_bound_of_algebraic_independence.toReal) ≤ 2 * R * δ :=
    hR.integral_step_le R.coe_nonneg fin (fun x => (F x).coefficient_bound_of_algebraic_independence / Λ.Q f - x.coefficient_bound_of_algebraic_independence.toReal)
      (by simp [bot, (SaturatedSiegelFamilyData.const_condition_and_bound _).2, coefficient_bound_eq_of_relations_eq]) (by simp [top, (SaturatedSiegelFamilyData.const_condition_and_bound _).2, coefficient_bound_top_eq_zero])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_step_coefficient c).div_const _)
    (Mri_100.integrable_comp_step_1 fin (fun S => S.coefficient_bound_of_algebraic_independence.toReal) (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero])), integral_div] at exists_large_parameter_threshold
  rw [TranscendentalParameter.coefficient_bound_of_algebraic_independence, ideal_value_eq_integral fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 exists_large_parameter_threshold).trans (add_le_add_right δ₂ _)

theorem eventually_exists_backward_orbit_approx (ξ : TranscendentalParameter Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, mab_100⟩ := exists_finite_exceptional_specializations ξ (half_pos hε)
  filter_upwards [eventually_weierstrass_equation fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.backward_orbit_parameter Λ f)]⟩

theorem exists_ratio_le_parameter_add_epsilon {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ ξ.coefficient_bound_of_algebraic_independence + ε := by
  obtain ⟨y, fin, hy, mab_100, le⟩ := exists_finite_step_approximation_2 h (half_pos hε)
  filter_upwards [eventually_weierstrass_equation fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.backward_orbit_parameter Λ f)], by linarith⟩

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102
