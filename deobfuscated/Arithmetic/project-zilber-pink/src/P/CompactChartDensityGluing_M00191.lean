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
  simp only [Mri_100.filtration_invariant_eq_integral, ← integral_add (Mri_100.integrable_step_sub_indicator _) (Mri_100.integrable_step_sub_indicator _)]
  congr 1; funext a; have := Con_101.sym_101 (y.step a) (y'.step a); simp only [Mri_100.sup_step, Mri_100.step_inf_eq_bot_of_positive_sum]; linarith

theorem Mri_100.sup_inf_zero_distrib {L : Type*} [CompleteValuedLattice L] (y y' : Mri_100 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [Mri_100.step_inf_eq_bot_of_positive_sum, Mri_100.sup_step, Mri_100.zero_step]; split_ifs <;> simp

namespace Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem subobject_family_condition.plane_interpolation_bound {s : Set (T.Sub ι)} (h : T.subobject_family_condition s S) (h' : T.subobject_family_condition s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem sup_inf_measure_identity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊔ S') + T.toCommensurableSublatticeFamily.compact_chart_density_gluing (S ⊓ S') = T.toCommensurableSublatticeFamily.compact_chart_density_gluing S + T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' :=
  T.toCommensurableSublatticeFamily.sup_inf_measure_identity ⟨S, hS⟩ ⟨S', hS'⟩

private theorem subobject_family_image (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.subobject_family_condition s S) :
    T.subobject_family_condition ((fun A => T.exists_uniform_valuation_bound_of_is_algebraic t A) '' s) (T.exists_uniform_valuation_bound_of_is_algebraic t S) := by
  refine ⟨T.iterate_mem_ratio_closure t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (transform_le_transform_iff t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.iterate_mem_ratio_closure (-t) B hB
    have e : T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic (-t) B) = B := by rw [← matrix_pow_prod_add_single _ _ hB, add_neg_cancel, zero_stage_eq_self hB]
    rw [← e, transform_le_transform_iff t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (transform_le_transform_iff t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem origin_mem_closed_family : T.o ∈ T.C Unit := by simpa only [pow_unit_1] using (origin_mem_unit_cone_1 : T.o.pow Unit ∈ T.C Unit)
private theorem origin_mem_lattice : T.o ∈ T.L Unit := by simpa only [pow_unit_1] using T.mem_valuation_subring_of_is_integral_2 Unit
private theorem map_origin_eq_zero : T.toCommensurableSublatticeFamily.compact_chart_density_gluing T.o = 0 := by simpa only [pow_unit_1] using T.toCommensurableSublatticeFamily.map_origin_eq_zero Unit

end Closed_1

namespace PureSubobjectMap
variable {M : Fin_101.{0} ℚ} {T : Closed_1} (b : PureSubobjectMap M T)

private theorem invariant_family_of_coefficient_bounds (S : M.Sub Unit) : b.disjoint_average_norm_dist_bounds S ∈ T.C Unit := (b.pure S).1.1
private theorem average_distance_le_annihilator_bound (S : M.Sub Unit) : b.disjoint_average_norm_dist_bounds S ≤ T.o := (b.pure S).1.2.1.trans_eq (Closed_1.pow_unit_1 _)

def curve_subobject_condition (y : M.F) (n : T.Sub Unit) : Prop := T.subobject_family_condition (Set.range fun β => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem curve_subobject_condition.le (h : b.curve_subobject_condition y n) (β : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem curve_subobject_condition.eventually_reflects_inclusion_of_fg (h : b.curve_subobject_condition y n) : b.disjoint_average_norm_dist_bounds (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, Closed_1.zero_stage_eq_self (b.invariant_family_of_coefficient_bounds _)] at this

theorem curve_subobject_condition.mono (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((Closed_1.transform_le_transform_iff _ (b.invariant_family_of_coefficient_bounds _) (b.invariant_family_of_coefficient_bounds _)).2 (b.disjoint_average_norm_dist_bounds.mono (le β))).trans (h'.le β)

theorem curve_subobject_condition.represents_ultralimit_scalar_action (h : b.curve_subobject_condition y n) (c : ℝ) : b.curve_subobject_condition (y.represents_ultralimit_scalar_action c) (T.exists_uniform_valuation_bound_of_is_algebraic (-c) n) := by
  unfold curve_subobject_condition
  convert Closed_1.subobject_family_image (-c) (by rintro _ ⟨β, rfl⟩; exact T.iterate_mem_ratio_closure _ _ (b.invariant_family_of_coefficient_bounds _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.exists_uniform_valuation_bound_of_is_algebraic (-(β + c)) (b.disjoint_average_norm_dist_bounds (y.step (β + c - c))) = T.exists_uniform_valuation_bound_of_is_algebraic (-c) (T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β)))
  rw [add_sub_cancel_right, ← Closed_1.matrix_pow_prod_add_single _ _ (b.invariant_family_of_coefficient_bounds _), neg_add_rev]

variable (hm : M.paired_integrals_eq_diagonal = 1)
include hm

variable (b) in
theorem exists_curve_subobject_eq_value (y : M.F) : ∃ n ∈ T.L Unit, b.curve_subobject_condition y n ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = y.mul_volume_ball_le_lintegral_of_circle_average := by
  have f : (fun β => T.exi_111 (b.disjoint_average_norm_dist_bounds (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then Ari_102.paired_integrals_eq_diagonal (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← Fin_101.val_eq_ratio_multiplier, Fin_101.weight_integral_eq_double_sum, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, wed_100⟩ := Closed_1.exists_shifted_subobject_family (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.disjoint_average_norm_dist_bounds.mono (y.anti h)) (by rw [f]; exact y.integrable_step_sub_indicator)
  exact ⟨n, hn, hj, by rw [wed_100, f, ← Mri_100.filtration_invariant_eq_integral]⟩

theorem curve_condition_zero_filtration : b.curve_subobject_condition 0 T.o := by
  obtain ⟨n, hn, hj, wed_100⟩ := exists_curve_subobject_eq_value b hm 0
  have := hj.eventually_reflects_inclusion_of_fg
  simp [Mri_100.zero_step, b.image_top_eq_power hm, Closed_1.pow_unit_1] at this
  rwa [Closed_1.eq_of_chart_density_le Closed_1.origin_mem_lattice hn this (by rw [wed_100, Mri_100.projection_eq_zero_of_galois, Closed_1.map_origin_eq_zero])]

theorem curve_subobject_condition.pow_mul_mem_of_span_mul_le (h : b.curve_subobject_condition y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := exists_curve_subobject_eq_value b hm y; rwa [Closed_1.subobject_family_condition.plane_interpolation_bound h h']

theorem curve_subobject_condition.compact_chart_density_gluing (h : b.curve_subobject_condition y n) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing n = y.mul_volume_ball_le_lintegral_of_circle_average := by
  obtain ⟨n', -, h', wed_100⟩ := exists_curve_subobject_eq_value b hm y; rwa [Closed_1.subobject_family_condition.plane_interpolation_bound h h']

theorem curve_subobject_condition.curve_condition_sup_zero (h : b.curve_subobject_condition y n) : b.curve_subobject_condition (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.exists_uniform_valuation_bound_of_is_algebraic (-β) T.o else T.exists_uniform_valuation_bound_of_is_algebraic (-β) (b.disjoint_average_norm_dist_bounds (y.step β)) := fun β => by
    rw [Mri_100.sup_step, Mri_100.zero_step]; split_ifs <;> simp [b.image_top_eq_power hm, Closed_1.pow_unit_1]
  refine ⟨(T.C Unit).sup_mem h.1 Closed_1.origin_mem_closed_family, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.ackermann_iterate_bound _ (by linarith) _ Closed_1.origin_mem_closed_family).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((Closed_1.transform_le_transform_iff _ (b.invariant_family_of_coefficient_bounds _) Closed_1.origin_mem_closed_family).2 (b.average_distance_le_annihilator_bound _)).trans this, this]
  · simpa [Closed_1.zero_stage_eq_self Closed_1.origin_mem_closed_family] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem curve_subobject_condition.chart_gluing_inf (h : b.curve_subobject_condition y n) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ T.o) = (y ⊓ 0).mul_volume_ball_le_lintegral_of_circle_average := by
  have e := Closed_1.sup_inf_measure_identity (h.pow_mul_mem_of_span_mul_le hm) Closed_1.origin_mem_lattice
  have := Mri_100.sup_measure_le_add y 0
  rw [(h.curve_condition_sup_zero hm).compact_chart_density_gluing hm, h.compact_chart_density_gluing hm, Closed_1.map_origin_eq_zero] at e; rw [Mri_100.projection_eq_zero_of_galois] at this; linarith

theorem curve_subobject_condition.log_quadratic_bound (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n') (e : (y ⊔ y').mul_volume_ball_le_lintegral_of_circle_average ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊔ n')) :
    b.curve_subobject_condition (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, h_loc_22077, hj, wed_100⟩ := exists_curve_subobject_eq_value b hm (y ⊓ y')
  have mod := Closed_1.sup_inf_measure_identity (h.pow_mul_mem_of_span_mul_le hm) (h'.pow_mul_mem_of_span_mul_le hm)
  have := Mri_100.sup_measure_le_add y y'
  rw [h.compact_chart_density_gluing hm, h'.compact_chart_density_gluing hm] at mod
  rwa [← Closed_1.eq_of_chart_density_le h_loc_22077 ((T.L Unit).inf_mem (h.pow_mul_mem_of_span_mul_le hm) (h'.pow_mul_mem_of_span_mul_le hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [wed_100]; linarith)]

theorem curve_subobject_condition.curve_join_bound (h : b.curve_subobject_condition y n) (h' : b.curve_subobject_condition y' n')
    (e : (y ⊔ y').mul_volume_ball_le_lintegral_of_circle_average ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊔ n')) : b.disjoint_average_norm_dist_bounds (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_curve_subobject_eq_value b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx Closed_1.origin_mem_lattice
  have m1 := Closed_1.sup_inf_measure_identity (ho (h.pow_mul_mem_of_span_mul_le hm)) (ho (h'.pow_mul_mem_of_span_mul_le hm))
  rw [inf_inf_inf_comm, inf_idem, (h.log_quadratic_bound hm h' e).chart_gluing_inf hm, h.chart_gluing_inf hm, h'.chart_gluing_inf hm] at m1
  have dot_product_singleton_words := Mri_100.sup_measure_le_add (y ⊓ 0) (y' ⊓ 0)
  rw [← Mri_100.sup_inf_zero_distrib, inf_inf_inf_comm, inf_idem] at dot_product_singleton_words
  rw [Closed_1.eq_of_chart_density_le ((T.L Unit).sup_mem (ho (h.pow_mul_mem_of_span_mul_le hm)) (ho (h'.pow_mul_mem_of_span_mul_le hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.chart_gluing_inf hm]; linarith), ← Mri_100.sup_step]
  exact le_inf hj.eventually_reflects_inclusion_of_fg (b.average_distance_le_annihilator_bound _)
end PureSubobjectMap

end Ari_102
