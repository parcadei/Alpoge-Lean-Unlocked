module

public import P.Place_M18843
public import P.UniformTestBounds_M09174
public import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

namespace Closed_1
variable {T : Closed_1} {A B n : T.Sub Unit}

theorem relation_ne_top (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise (N := T.toCommensurableSublatticeFamily) ⟨A, hA⟩ ⟨B, hB⟩

theorem eq_of_reverse_measure_le (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (wed_100 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing B ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := chart_density_sub_bound hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (relation_ne_top hB hA)

theorem le_of_relative_measure_arbitrarily_small (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem relative_value_neg_to_real (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n).toReal = ε := by
  have hC := T.matrix_card_le _ hn
  have le : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n := (zero_stage_eq_self hC).ge.trans (span_power_bound_antitone_1 (by linarith) hC)
  rw [chart_density_sub_bound (transform_mem_of_mem _ hn) hn le, chart_density_shift _ hn]
  simp

theorem le_of_forall_neg_epsilon (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n ≠ ∞ := fun ε =>
    relation_ne_top (transform_mem_of_mem _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n := fun ε hε => by
    simpa only [T.ree_100 (h ε hε), zero_add] using T.rel_triangle_1 A (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n
  refine le_of_relative_measure_arbitrarily_small (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← relative_value_neg_to_real hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem Bounded_1.exists_uniform_valuation_bound_of_is_algebraic {φ : ℝ} (h : T.Bounded_1 n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.Bounded_1 (T.exists_uniform_valuation_bound_of_is_algebraic t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := base_mem_unit
  exact ⟨(span_power_bound_antitone_1 (by linarith [le_abs_self t]) ho).trans
      ((matrix_pow_prod_add_single t φ ho).trans_le ((transform_le_transform_iff t (T.iterate_mem_ratio_closure _ _ ho) hn).2 h.1)),
    ((transform_le_transform_iff t hn (T.iterate_mem_ratio_closure _ _ ho)).2 h.2).trans
      ((matrix_pow_prod_add_single t (-φ) ho).symm.trans_le (span_power_bound_antitone_1 (by linarith [neg_abs_le t]) ho))⟩

end Closed_1

namespace Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {y : Mri_100 𝔏} {R φ δ : ℝ}

theorem filtration_point_le (hy : y.BoundedFiltration R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (y.step β)) ≤ n) : (v.filtration_point y).pt.1 ≤ n := by
  refine Closed_1.le_of_relative_measure_arbitrarily_small (Closed_1.relation_ne_top (v.filtration_point y).pt.2 hn) fun δ hδ => ?_
  set z := y.modular_transition δ 0 hδ
  have hz : (v.filtration_point z).pt.1 ≤ n := (v.finite_range_condition z (hy.finite_range_modular_transition hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((Closed_1.transform_le_transform_iff _ (v.pure _).1 (v.pure _).1).2 (v.disjoint_average_norm_dist_bounds.mono (Mri_100.transition_step_zero_le y hδ β))).trans
        (h β)
  have exi_200 : v.T.rel (v.filtration_point y).pt.1 n ≤ v.T.rel (v.filtration_point y).pt.1 (v.filtration_point z).pt.1 := by
    simpa only [v.T.ree_100 hz, add_zero] using v.T.rel_triangle_1 _ (v.filtration_point z).pt.1 n
  refine (ENNReal.toReal_mono (Closed_1.relation_ne_top (v.filtration_point y).pt.2 (v.filtration_point z).pt.2) exi_200).trans
    <| (Closed_1.rel_to_real_le_dist _ _).trans <| (v.filtration_point_lipschitz.dist_le_mul y z).trans ?_
  simpa [v.pairing_singleton_eq_integral] using Mri_100.dist_discretization_le (θ := 0) hδ y

theorem boundary_difference_distance_bound (y y' : Mri_100 𝔏) {n} (h0 : v.compact_chart_density_gluing n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n ProjectiveKobayashiChain.o := by
  have key := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o h0 v.map_origin_eq_zero
  simp only [v.base_value_eq_zero, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact Mri_100.projection_dist_le_1 v.pairing_singleton_eq_integral y y'

theorem lipschitz_difference_bound (y : Mri_100 𝔏) {n n'} (h0 : v.compact_chart_density_gluing n = 0) (h_loc_23187 : v.compact_chart_density_gluing n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * isi_100 y * dist n n' := by
  have eq_zero_of_derivation_relation : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.bound_smul 0 0 0 m
  have key := (v.filtration_projection_properties y 0).2.2.2.2 n n' h0 h_loc_23187
  simp only [eq_zero_of_derivation_relation, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact Mri_100.projection_dist_le_1 v.pairing_singleton_eq_integral y 0

theorem relative_weight_bot_eq_zero (n : v.T.toCommensurableSublatticeFamily.X) : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊥) n.pt.1 = 0 := by
  rw [v.local_image_bot]
  exact Closed_1.measure_bot_eq_zero n.pt.2

theorem relative_weight_top_eq_zero {n : v.T.toCommensurableSublatticeFamily.X} (h0 : v.compact_chart_density_gluing n = 0) :
    v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊤) n.pt.1 = 0 := by
  have e := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at e
  rw [v.image_top_eq_power, e, show v.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 from h0, mul_zero]

theorem relative_weight_difference_le {n : v.T.toCommensurableSublatticeFamily.X} (hb : v.T.Bounded_1 n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S') n.pt.1 - v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.lift_value_eq] using
    Closed_1.relative_weight_rank_difference (v.pure S) (v.pure S') (v.disjoint_average_norm_dist_bounds.mono h) n.pt.2 hb

theorem discretized_filtration_comparison (hy : y.BoundedFiltration R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toCommensurableSublatticeFamily.X}
    (h0 : v.compact_chart_density_gluing n = 0) (hb : v.T.Bounded_1 n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (C i)) n.pt.1| ≤
      δ * (2 * dist n ProjectiveKobayashiChain.o + φ) := by
  set z := y.modular_transition δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step (i * δ))) n.pt.1 := by
    rw [v.coefficient_eq_step_integral z (hy.finite_range_modular_transition hδ) n h0]
    exact hy.integral_step_eq_sum_2 hδ (fun S => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) n.pt.1) (v.relative_weight_bot_eq_zero n)
      (v.relative_weight_top_eq_zero h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n ProjectiveKobayashiChain.o :=
    (v.boundary_difference_distance_bound y z h0).trans (by
    gcongr; simpa [v.pairing_singleton_eq_integral] using Mri_100.dist_discretization_le (θ := 0) hδ y)
  have exists_derivative_valuation_step := sum_ioc_sub_succ (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at exists_derivative_valuation_step
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [CompleteValuedLattice.val_le_total a, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one b, v.pairing_singleton_eq_integral]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step (i * δ))) n.pt.1 - v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.relative_weight_difference_le hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (Con_101.val_mono (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, exists_derivative_valuation_step]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end Place_1

end Ari_102
