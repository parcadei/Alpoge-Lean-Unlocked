module

public import P.PrimeConditionChangePoint_M58295

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.FiniteStepFiltration

open Ari_102

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem eventually_top_of_finite_range {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.step_is_complete_filtration.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.step_is_complete_filtration.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem eventually_step_eq_bot {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.step_is_complete_filtration.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.step_is_complete_filtration.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem measurable_set_step_fiber (y : Mri_100 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.step_is_complete_filtration.anti hc.1
  have h2 : y.step z ≤ y.step c := y.step_is_complete_filtration.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem measurable_comp_finite_step {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have h_loc_4613 : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [h_loc_4613]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    measurable_set_step_fiber y S

theorem step_subobject_weight_bound {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toCommensurableSublatticeFamily.X}
    (hk : v.compact_chart_density_gluing k = 0) : Integrable fun β : ℝ => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step β)) k.pt.1 := by
  have matrix_comparison_of_local_data : v.T.toCommensurableSublatticeFamily.compact_chart_density_gluing k.pt.1 = 0 := hk
  have adjoin_range_comp_eq_top : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊤) k.pt.1 = 0 := by
    have h := Closed_1.measure_pow_eq_card_mul (T := v.T) (ι := Unit) k.pt.2
    rw [Closed_1.pow_unit_1, matrix_comparison_of_local_data, mul_zero] at h
    rw [v.image_top_eq_power]
    exact h
  have h_lt_1256 : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊥) k.pt.1 = 0 := by
    rw [v.local_image_bot]
    exact Closed_1.measure_bot_eq_zero k.pt.2
  obtain ⟨a, ha⟩ := eventually_top_of_finite_range hy
  obtain ⟨b, hb⟩ := eventually_step_eq_bot hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) k.pt.1|).bddAbove
  have hmeas := measurable_comp_finite_step hy fun S => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), adjoin_range_comp_eq_top, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), h_lt_1256, abs_zero]

end ExtendedRiemannHypothesis_1.Sub_100.FiniteStepFiltration

