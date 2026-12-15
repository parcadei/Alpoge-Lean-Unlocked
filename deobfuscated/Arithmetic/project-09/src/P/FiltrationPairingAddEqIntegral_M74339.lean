module

public import P.ExistsFiniteFiberOffExceptionalSet_M82523
public import P.FiltrationDegreeEqIntegral_M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 Con_101
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace PolynomialIntegrals_3

def iterate_growth_rate (x : IterateGrowthBounds Λ M) : EReal := -(x.coefficient_bound_of_algebraic_independence : EReal)

theorem coefficient_bound_top_eq_zero : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊤ : IterateGrowthBounds Λ M) = 0 := IterateGrowthBounds.map_top_unit (Λ := Λ) (M := M) ▸ IterateGrowthBounds.coefficient_bound_eq_zero ⊤
theorem coefficient_bound_eq_of_relations_eq : IterateGrowthBounds.coefficient_bound_of_algebraic_independence (⊥ : IterateGrowthBounds Λ M) = 0 := IterateGrowthBounds.relation_bot_eq_bot (Λ := Λ) (M := M) ▸ IterateGrowthBounds.coefficient_bound_eq_zero ⊥

omit [Infinite K] in
private theorem le_growth_rate_iff {x : IterateGrowthBounds Λ M} {c : EReal} : c ≤ iterate_growth_rate x ↔ c ≤ 0 ∧ x.coefficient_bound_of_algebraic_independence ≤ (-c).toENNReal := by
  rw [iterate_growth_rate, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem iterate_growth_supermodular : Mri_100.SupermodularDegree (iterate_growth_rate : IterateGrowthBounds Λ M → EReal) where
  bot := by simp [iterate_growth_rate, coefficient_bound_eq_of_relations_eq]
  top := by simp [iterate_growth_rate, coefficient_bound_top_eq_zero]
  ne_top x := by simp [iterate_growth_rate]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [iterate_growth_rate, iterate_growth_rate, iterate_growth_rate, iterate_growth_rate, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact IterateGrowthBounds.coefficient_bound_add_le x y
  eventually_cone_projection_mem := by
    let := Con_101.measure_metric (L := IterateGrowthBounds Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact le_growth_rate_iff.2 ⟨(le_growth_rate_iff.1 (hx 0)).1, IterateGrowthBounds.bound_of_tendsto x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (le_growth_rate_iff.1 (hx i)).2⟩

theorem constant_coordinate_relation : Mri_100.ExtremalGrowthParameter (iterate_growth_rate : IterateGrowthBounds Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [iterate_growth_rate, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [Mri_100.zero_step]
  split_ifs <;> simp [iterate_growth_rate, coefficient_bound_top_eq_zero, coefficient_bound_eq_of_relations_eq]

theorem filtration_pairing_add_eq_integral (ξ : TranscendentalParameter Λ M) : Mri_100.local_derivation_defect iterate_growth_rate 0 ξ = ξ.ideal_tuple_condition := by
  simp [Mri_100.local_derivation_defect, TranscendentalParameter.ideal_tuple_condition, iterate_growth_rate, sub_eq_add_neg]

theorem lower_semicontinuous_ideal_condition : LowerSemicontinuous (TranscendentalParameter.ideal_tuple_condition : TranscendentalParameter Λ M → ℝ≥0∞) :=
  funext (filtration_pairing_add_eq_integral (Λ := Λ) (M := M)) ▸ constant_coordinate_relation.lower_semicontinuous_derivation_defect iterate_growth_supermodular

theorem step_bound_ne_top {ξ : TranscendentalParameter Λ M} (fin : (range ξ.step).Finite) (h : ξ.transcendental_parameter_condition) (a : ℝ) : (ξ.step a).coefficient_bound_of_algebraic_independence ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := Mri_100.exists_left_step_eq fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem ideal_value_eq_integral {ξ : TranscendentalParameter Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).coefficient_bound_of_algebraic_independence ≠ ∞) :
    ξ.ideal_tuple_condition = ENNReal.ofReal (∫ a, (ξ.step a).coefficient_bound_of_algebraic_independence.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Mri_100.integrable_comp_step_1 fin (fun S => S.coefficient_bound_of_algebraic_independence.toReal) (by simp [coefficient_bound_eq_of_relations_eq]) (by simp [coefficient_bound_top_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), TranscendentalParameter.ideal_tuple_condition]

theorem exists_finite_step_approximation_2 {ξ : TranscendentalParameter Λ M} (h : ξ.transcendental_parameter_condition) {ε : ℝ} (hε : 0 < ε) : ∃ y : TranscendentalParameter Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) ∧ dist ξ y < ε ∧ y.coefficient_bound_of_algebraic_independence ≤ ξ.coefficient_bound_of_algebraic_independence := by
  obtain ⟨y, fin, -, mab_100, le⟩ := constant_coordinate_relation.exists_step_filtration_approximation iterate_growth_supermodular ξ hε
  rw [filtration_pairing_add_eq_integral, filtration_pairing_add_eq_integral] at le
  exact ⟨y, fin, step_bound_ne_top fin (ne_top_of_le_ne_top h le), mab_100, ENNReal.toReal_mono h le⟩

theorem exists_finite_exceptional_specializations (ξ : TranscendentalParameter Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : TranscendentalParameter Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).coefficient_bound_of_algebraic_independence ≠ ∞) ∧ dist ξ y < ε := by
  have dense := Mri_100.dense_finite_step_filtrations (𝒟 := {x : IterateGrowthBounds Λ M | x.coefficient_bound_of_algebraic_independence ≠ ∞}) (by simp [coefficient_bound_top_eq_zero]) (by simp [coefficient_bound_eq_of_relations_eq])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (IterateGrowthBounds.coefficient_bound_add_le x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, mab_100⟩ := x.2 _ (half_pos hδ)
      exact ⟨IterateGrowthBounds.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (IterateGrowthBounds.generator_bound_le_div f 𝔟 h),
        ((IterateGrowthBounds.product_bound_iff x (IterateGrowthBounds.gen Λ f 𝔟 h) _).2 mab_100).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, mab_100⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, mab_100⟩

end PolynomialIntegrals_3
end weighted_atlas_transform
end Ari_102
