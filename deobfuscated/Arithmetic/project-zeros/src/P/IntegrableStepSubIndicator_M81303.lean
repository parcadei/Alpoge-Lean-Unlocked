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
  exact integrable_sub_step c.anti c.fin
    (fun a ha => le_antisymm (model_le_const_top _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_step_coefficient (c : FixedPairDecomposition M) : Integrable fun a => (c.step a).coefficient_bound_of_algebraic_independence := by
  simpa [(SaturatedSiegelFamilyData.const_condition_and_bound ⊤).2] using integrable_step_sub_indicator_2 c SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence (SaturatedSiegelFamilyData.const_condition_and_bound ⊥).2

def fixed_pair_of_finite_monotone (y : TranscendentalParameter Λ M) (fin : (range y.step).Finite) (F : IterateGrowthBounds Λ M → SaturatedSiegelFamilyData M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).polynomial_measure_principle) (top : F ⊤ = SaturatedSiegelFamilyData.const ⊤)
        (bot : F ⊥ = SaturatedSiegelFamilyData.const ⊥) : FixedPairDecomposition M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := Mri_100.exists_left_step_eq fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem generator_eq_specialization_relation {f : ℕ} {𝔟 : SaturatedSiegelFamilyData M} {S : M.Sub Unit} (e : 𝔟 = SaturatedSiegelFamilyData.const S) (h : 𝔟.polynomial_measure_principle) :
    IterateGrowthBounds.gen Λ f 𝔟 h = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S := by
  subst e
  exact IterateGrowthBounds.ext fun s => congrFun (generate_constant_model f S h) s

theorem eventually_weierstrass_equation {y : TranscendentalParameter Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist y (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤
        y.coefficient_bound_of_algebraic_independence + ε := by
  obtain ⟨R, hR⟩ := Mri_100.exists_bound_of_finite_step_range fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, h_loc_11568⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.coefficient_bound_of_algebraic_independence ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (IterateGrowthBounds Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [exists_monotone_window_with_bound fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have window_of_bad_reduction : ∀ a, Num_100 (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := fixed_pair_of_finite_monotone y fin F mono (fun a => (window_of_bad_reduction a).fin) top bot
  have step : ∀ a, (c.backward_orbit_parameter Λ f).step a = IterateGrowthBounds.gen Λ f (F (y.step a)) (window_of_bad_reduction a).fin := fun a =>
      IsCompleteFiltration.step_eq_1 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : Mri_100.BoundedFiltration (c.backward_orbit_parameter Λ f) R :=
      ⟨fun a ha => by rw [step, generator_eq_specialization_relation ((congrArg F (hR.low a ha)).trans top), IterateGrowthBounds.map_top_unit],
        fun a ha => by rw [step, generator_eq_specialization_relation ((congrArg F (hR.high a ha)).trans bot), IterateGrowthBounds.relation_bot_eq_bot]⟩
    refine (Mri_100.dist_le_of_near_nonneg_pairing (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (rel_le_controlled_product _ _).trans (window_of_bad_reduction a).mab_100
    · rw [step]
      exact (rel_le_controlled_product _ _).trans ((controlled_product_with_indicator_comm _ _).trans_le (window_of_bad_reduction a).mab_100)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have h_loc_14963 : y.coefficient_bound_of_algebraic_independence = ∫ a, (y.step a).coefficient_bound_of_algebraic_independence.toReal := by
      rw [TranscendentalParameter.coefficient_bound_of_algebraic_independence, ideal_value_eq_integral fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have h_loc_19286 : Integrable fun a => (y.step a).coefficient_bound_of_algebraic_independence.toReal := by
      simpa [coefficient_bound_top_eq_zero] using integrable_sub_step y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : IterateGrowthBounds Λ M => x.coefficient_bound_of_algebraic_independence.toReal)
            (by simp [coefficient_bound_eq_of_relations_eq])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [FixedPairDecomposition.coefficient_bound_of_algebraic_independence, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).coefficient_bound_of_algebraic_independence.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrable_step_coefficient c).div_const _) (h_loc_19286.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).coefficient_bound_of_algebraic_independence / (Λ.Q f : ℝ) ≤
        (y.step a).coefficient_bound_of_algebraic_independence.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (window_of_bad_reduction a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = SaturatedSiegelFamilyData.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (SaturatedSiegelFamilyData.const_condition_and_bound S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add h_loc_19286 ii, ← h_loc_14963, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem eventually_exists_backward_orbit_approx (ξ : TranscendentalParameter Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := exists_finite_exceptional_specializations ξ (half_pos hε)
  filter_upwards [eventually_weierstrass_equation fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem exists_ratio_le_parameter_add_epsilon {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : FixedPairDecomposition M, dist ξ (c.backward_orbit_parameter Λ f) ≤ ε ∧ c.coefficient_bound_of_algebraic_independence / Λ.Q f ≤ ξ.coefficient_bound_of_algebraic_independence + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := exists_finite_step_approximation_2 h (half_pos hε)
  filter_upwards [eventually_weierstrass_equation fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102
