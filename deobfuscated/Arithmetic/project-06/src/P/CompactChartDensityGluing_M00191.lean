module

public import P.LocalSubspaceMap_M12628
public import P.RelToRealEqSub_M97063
import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Ari_102

theorem Mri_100.sup_measure_le_add {L : Type*} [CompleteValuedLattice L] (y y' : Mri_100 L) :
    (y ⊔ y').mul_volume_ball_le_lintegral_of_circle_average + (y ⊓ y').mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average + y'.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [Mri_100.filtration_invariant_eq_integral]
  rw [← integral_add (Mri_100.integrable_step_sub_indicator _) (Mri_100.integrable_step_sub_indicator _),
    ← integral_add (Mri_100.integrable_step_sub_indicator _) (Mri_100.integrable_step_sub_indicator _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Mri_100.sup_step, Mri_100.step_inf_eq_bot_of_positive_sum]
  linarith [Con_101.sym_101 (y.step a) (y'.step a)]

theorem Mri_100.sup_inf_zero_distrib {L : Type*} [CompleteValuedLattice L] (y y' : Mri_100 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [Mri_100.sup_step, Mri_100.step_inf_eq_bot_of_positive_sum, Mri_100.zero_step]
  split_ifs <;> simp

namespace Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem subobject_family_condition.plane_interpolation_bound {s : Set (T.Sub ι)} (h : T.subobject_family_condition s S) (h' : T.subobject_family_condition s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem sup_inf_measure_identity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊔ S') + T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊓ S') = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S + T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' :=
  CommensurableSublatticeFamily.sup_inf_measure_identity ⟨S, hS⟩ ⟨S', hS'⟩
end Closed_1

namespace PureSubobjectMap
variable {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T)

def curve_subobject_condition (y : M.F) (n : T.Sub Unit) : Prop := T.subobject_family_condition (Set.range fun β => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem invariant_family_of_coefficient_bounds (S : M.Sub Unit) : b.disjoint_average_norm_dist_bounds S ∈ T.C Unit := (b.pure S).1.1

theorem curve_subobject_condition.le (h : b.curve_subobject_condition y n) (β : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem curve_subobject_condition.eventually_reflects_inclusion_of_fg (h : b.curve_subobject_condition y n) : b.disjoint_average_norm_dist_bounds (y.step 0) ≤ n := by
  simpa only [neg_zero, Closed_1.zero_stage_eq_self (invariant_family_of_coefficient_bounds _)] using h.le 0

theorem curve_subobject_condition.mono (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((Closed_1.transform_le_transform_iff _ (invariant_family_of_coefficient_bounds _) (invariant_family_of_coefficient_bounds _)).2 (b.disjoint_average_norm_dist_bounds.mono (le β))).trans (h'.le β)

theorem curve_subobject_condition.represents_ultralimit_scalar_action (h : b.curve_subobject_condition y n) (c : ℝ) : b.curve_subobject_condition (y.represents_ultralimit_scalar_action c) (T.exists_uniform_valuation_bound_of_is_algebraic (-c) n) := by
  have term : ∀ β, T.exists_uniform_valuation_bound_of_is_algebraic (-(β + c)) (b.disjoint_average_norm_dist_bounds ((y.represents_ultralimit_scalar_action c).step (β + c))) =
      T.exists_uniform_valuation_bound_of_is_algebraic (-c) (T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β))) := fun β => by
    rw [Mri_100.shift_step, add_sub_cancel_right, ← Closed_1.matrix_pow_prod_add_single _ _ (invariant_family_of_coefficient_bounds _), neg_add, add_comm]
  refine ⟨T.iterate_mem_ratio_closure _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (Closed_1.transform_le_transform_iff _ (T.iterate_mem_ratio_closure _ _ (invariant_family_of_coefficient_bounds _)) h.1).2 (h.le β)
  · have back : B = T.exists_uniform_valuation_bound_of_is_algebraic (-c) (T.exists_uniform_valuation_bound_of_is_algebraic c B) := by rw [← Closed_1.matrix_pow_prod_add_single _ _ hB, neg_add_cancel, Closed_1.zero_stage_eq_self hB]
    have h_loc_13642 := T.iterate_mem_ratio_closure c B hB
    rw [back, Closed_1.transform_le_transform_iff _ h.1 h_loc_13642]
    refine h.2.2 _ h_loc_13642 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← Closed_1.transform_le_transform_iff (-c) (T.iterate_mem_ratio_closure _ _ (invariant_family_of_coefficient_bounds    _)) h_loc_13642, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.paired_integrals_eq_diagonal = 1)
include hm

theorem curve_condition_zero_filtration : b.curve_subobject_condition 0 T.o := by
  have ho : T.o ∈ T.C Unit := int_102.Sub.pow_unit_1 T.o ▸ Closed_1.origin_mem_unit_cone_1
  have top : b.disjoint_average_norm_dist_bounds (⊤ : M.Sub Unit) = T.o := (b.image_top_eq_power hm).trans (int_102.Sub.pow_unit_1 _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [Mri_100.zero_step]
    split_ifs with hβ
    · rw [top]
      exact T.ackermann_iterate_bound _ (neg_nonneg.2 hβ) _ ho
    · rw [b.local_image_bot, Closed_1.transform_bot_1]
      exact bot_le
  · simpa only [Mri_100.zero_step, le_refl, ite_true, top, neg_zero, Closed_1.zero_stage_eq_self ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem exists_curve_subobject_eq_value (y : M.F) : ∃ n ∈ T.L Unit, b.curve_subobject_condition y n ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = y.mul_volume_ball_le_lintegral_of_circle_average := by
  have mass : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hm
  have e : (fun β => T.exi_111 (b.disjoint_average_norm_dist_bounds (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, Fin_101.val_eq_ratio_multiplier]
  rw [Mri_100.filtration_invariant_eq_integral, ← e]
  exact Closed_1.exists_shifted_subobject_family (fun β => (b.pure _).1) (fun _ _ le => b.disjoint_average_norm_dist_bounds.mono (y.anti le))
    (e ▸ Mri_100.integrable_step_sub_indicator y)

theorem curve_subobject_condition.pow_mul_mem_of_span_mul_le (h : b.curve_subobject_condition y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.exists_curve_subobject_eq_value hm y
  Closed_1.subobject_family_condition.plane_interpolation_bound h' h ▸ mem

theorem curve_subobject_condition.compact_chart_density_gluing (h : b.curve_subobject_condition y n) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = y.mul_volume_ball_le_lintegral_of_circle_average :=
  let ⟨_, _, h', compact_chart_density_gluing⟩ := b.exists_curve_subobject_eq_value hm y
  Closed_1.subobject_family_condition.plane_interpolation_bound h' h ▸ compact_chart_density_gluing

theorem curve_subobject_condition.curve_condition_sup_zero (h : b.curve_subobject_condition y n) : b.curve_subobject_condition (y ⊔ 0) (n ⊔ T.o) := by
  have zero := curve_condition_zero_filtration (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.exists_curve_subobject_eq_value hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [Mri_100.zero_step] at term
  rw [Mri_100.sup_step, Mri_100.zero_step]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem curve_subobject_condition.chart_gluing_inf (h : b.curve_subobject_condition y n) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ T.o) = (y ⊓ 0).mul_volume_ball_le_lintegral_of_circle_average := by
  have zero := curve_condition_zero_filtration (b := b) hm
  have e := Closed_1.sup_inf_measure_identity (h.pow_mul_mem_of_span_mul_le hm) (zero.pow_mul_mem_of_span_mul_le hm)
  rw [(h.curve_condition_sup_zero hm).compact_chart_density_gluing hm, h.compact_chart_density_gluing hm, zero.compact_chart_density_gluing hm] at e
  linarith [Mri_100.sup_measure_le_add y 0]

theorem curve_subobject_condition.log_quadratic_bound (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n') (e : (y ⊔ y').mul_volume_ball_le_lintegral_of_circle_average ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊔ n')) :
    b.curve_subobject_condition (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', compact_chart_density_gluing⟩ := b.exists_curve_subobject_eq_value hm (y ⊓ y')
  refine Closed_1.eq_of_chart_density_le mem ((T.L _).inf_mem (h.pow_mul_mem_of_span_mul_le hm) (h'.pow_mul_mem_of_span_mul_le hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have sym_101 := Closed_1.sup_inf_measure_identity (h.pow_mul_mem_of_span_mul_le hm) (h'.pow_mul_mem_of_span_mul_le hm)
  rw [h.compact_chart_density_gluing hm, h'.compact_chart_density_gluing hm] at sym_101
  linarith [Mri_100.sup_measure_le_add y y']

theorem curve_subobject_condition.curve_join_bound (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n')
    (e : (y ⊔ y').mul_volume_ball_le_lintegral_of_circle_average ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊔ n')) : b.disjoint_average_norm_dist_bounds (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (curve_condition_zero_filtration (b := b) hm).pow_mul_mem_of_span_mul_le hm
  have hn := (T.L _).inf_mem (h.pow_mul_mem_of_span_mul_le hm) ho
  have hn' := (T.L _).inf_mem (h'.pow_mul_mem_of_span_mul_le hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.exists_curve_subobject_eq_value hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine Closed_1.eq_of_chart_density_le ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have sym_101 := Closed_1.sup_inf_measure_identity hn hn'
    have h_loc_6284 := Mri_100.sup_measure_le_add (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.chart_gluing_inf hm, h'.chart_gluing_inf hm, (h.log_quadratic_bound hm h' e).chart_gluing_inf hm] at sym_101
    rw [← inf_inf_distrib_right, ← Mri_100.sup_inf_zero_distrib] at h_loc_6284
    rw [hN.chart_gluing_inf hm]
    linarith
  rw [eq]
  exact le_inf hN.eventually_reflects_inclusion_of_fg ((b.pure _).1.2.1.trans (int_102.Sub.pow_unit_1 _).le)
end PureSubobjectMap

end Ari_102
