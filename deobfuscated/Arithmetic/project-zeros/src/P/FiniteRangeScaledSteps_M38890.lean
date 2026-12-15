module

public import P.Place_M18843
public import P.PowUnit_M38715
public import P.FrameDistSqEqIntegral_M53332
public import P.IntegrableOnPositiveRay_M56139
public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.CoordinateFrameHypotheses
open Ari_102 MeasureTheory

theorem is_lub_range_sup {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)

theorem finite_range_step_sup {a b : Mri_100 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem finite_range_scaled_steps {b : Mri_100 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.represents_ultralimit_scalar_action r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem filtration_point_sup {a b : Mri_100 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.disjoint_average_norm_dist_bounds (a.step c ⊔ b.step c') = v.disjoint_average_norm_dist_bounds (a.step c) ⊔ v.disjoint_average_norm_dist_bounds (b.step c')) :
    (v.filtration_point (a ⊔ b)).pt.1 = (v.filtration_point a).pt.1 ⊔ (v.filtration_point b).pt.1 := by
  have key : (fun β : ℝ => v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds ((a ⊔ b).step β))) =
      fun β => v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (a.step β)) ⊔ v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (b.step β)) := by
    funext β
    show v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (a.step β ⊔ b.step β)) = _
    rw [hex, Closed_1.transform_sup (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.finite_range_condition (a ⊔ b) (finite_range_step_sup ha hb)
  rw [key] at h1
  exact h1.unique (is_lub_range_sup (v.finite_range_condition a ha) (v.finite_range_condition b hb))

theorem scaled_join_projection_eq (a b : Mri_100 𝔏) (r : ℝ) : Mri_100.exists_monic_annihilator_of_commute a b r = (a ⊔ b.represents_ultralimit_scalar_action r).mul_volume_ball_le_lintegral_of_circle_average - (b.represents_ultralimit_scalar_action r).mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.filtration_invariant_eq_integral, Mri_100.filtration_invariant_eq_integral,
    ← integral_sub (Mri_100.integrable_step_sub_indicator _) (Mri_100.integrable_step_sub_indicator _)]
  unfold Mri_100.exists_monic_annihilator_of_commute
  congr 1
  funext c
  have e1 : (a ⊔ b.represents_ultralimit_scalar_action r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.represents_ultralimit_scalar_action r).step c = b.step (c - r) := rfl
  rw [Con_101.rel_eq_val_sup_sub, e1, e2]
  ring

theorem filtration_point_estimate {a b : Mri_100 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.disjoint_average_norm_dist_bounds (a.step c ⊔ b.step c') = v.disjoint_average_norm_dist_bounds (a.step c) ⊔ v.disjoint_average_norm_dist_bounds (b.step c')) (r : ℝ) :
    ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (v.filtration_point a) (v.filtration_point b) r = (a ⊔ b.represents_ultralimit_scalar_action r).mul_volume_ball_le_lintegral_of_circle_average - (b.represents_ultralimit_scalar_action r).mul_volume_ball_le_lintegral_of_circle_average := by
  have h_loc_20222 : ShiftedValuedLattice.shift r (v.filtration_point b).pt = (v.filtration_point (b.represents_ultralimit_scalar_action r)).pt := by
    apply Subtype.ext
    rw [v.filtration_point_scalar_action]
    show ((v.T.toCommensurableSublatticeFamily.shift r Unit) (v.filtration_point b).pt).1 = _
    rw [v.T.matrix_family_identity (-r) (v.filtration_point b).pt, neg_neg]
  have hex' : ∀ c c', v.disjoint_average_norm_dist_bounds (a.step c ⊔ (b.represents_ultralimit_scalar_action r).step c') =
      v.disjoint_average_norm_dist_bounds (a.step c) ⊔ v.disjoint_average_norm_dist_bounds ((b.represents_ultralimit_scalar_action r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.filtration_point a).pt ⊔ (v.filtration_point (b.represents_ultralimit_scalar_action r)).pt = (v.filtration_point (a ⊔ b.represents_ultralimit_scalar_action r)).pt := by
    apply Subtype.ext
    rw [filtration_point_sup v ha (finite_range_scaled_steps hb r) hex']
    rfl
  unfold ProjectiveKobayashiChain.exists_monic_annihilator_of_commute
  rw [h_loc_20222, Con_101.rel_eq_val_sup_sub, hj]
  show v.compact_chart_density_gluing (v.filtration_point (a ⊔ b.represents_ultralimit_scalar_action r)) - v.compact_chart_density_gluing (v.filtration_point (b.represents_ultralimit_scalar_action r)) = _
  rw [v.filtration_point_value, v.filtration_point_value]

theorem dist_filtration_point {a b : Mri_100 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.disjoint_average_norm_dist_bounds (a.step c ⊔ b.step c') = v.disjoint_average_norm_dist_bounds (a.step c) ⊔ v.disjoint_average_norm_dist_bounds (b.step c')) :
    dist (v.filtration_point a) (v.filtration_point b) = dist a b := by
  have hex' : ∀ c c', v.disjoint_average_norm_dist_bounds (b.step c ⊔ a.step c') = v.disjoint_average_norm_dist_bounds (b.step c) ⊔ v.disjoint_average_norm_dist_bounds (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral]
  simp_rw [filtration_point_estimate v ha hb hex, filtration_point_estimate v hb ha hex', scaled_join_projection_eq]

end com_125.CoordinateFrameHypotheses
