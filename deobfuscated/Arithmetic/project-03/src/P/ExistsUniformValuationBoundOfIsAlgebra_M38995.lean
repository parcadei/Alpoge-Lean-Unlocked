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
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.rel_triangle_1 A _ B)

theorem eq_of_reverse_measure_le (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (wed_100 : T.toCommensurableSublatticeFamily.compact_chart_density_gluing B ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.chart_density_strict_mono Unit lt).not_ge wed_100)

theorem le_of_relative_measure_arbitrarily_small (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem relative_value_neg_to_real (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n).toReal = ε := by
  have hC := T.matrix_card_le _ hn
  have le : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n := (zero_stage_eq_self hC).ge.trans (span_power_bound_antitone_1 (by linarith) hC)
  have := chart_density_sub (transform_mem_of_mem (-ε) hn) hn
  rw [exists_common_coordinate_indexing, T.ree_100 le, chart_density_shift _ hn] at this
  simpa using this

theorem le_of_forall_neg_epsilon (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-ε) n) n := fun ε hε =>
    (T.rel_triangle_1 A _ n).trans (by rw [T.ree_100 (h ε hε), zero_add])
  have fin := fun ε => relation_ne_top (transform_mem_of_mem (-ε) hn) hn
  exact le_of_relative_measure_arbitrarily_small (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relative_value_neg_to_real hn hε.le).le

theorem Bounded_1.exists_uniform_valuation_bound_of_is_algebraic {φ : ℝ} (h : T.Bounded_1 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.Bounded_1 (T.exists_uniform_valuation_bound_of_is_algebraic t n) (φ + |t|) := by
  have ho := fun s => T.iterate_mem_ratio_closure s _ (base_mem_unit (T := T))
  constructor
  · refine (span_power_bound_antitone_1 (show t + φ ≤ _ by linarith [le_abs_self t]) base_mem_unit).trans ?_
    rw [matrix_pow_prod_add_single _ _ base_mem_unit]
    exact (transform_le_transform_iff t (ho _) hn).2 h.1
  · refine le_trans ?_ (span_power_bound_antitone_1 (show _ ≤ t + -φ by linarith [neg_abs_le t]) base_mem_unit)
    rw [matrix_pow_prod_add_single _ _ base_mem_unit]
    exact (transform_le_transform_iff t hn (ho _)).2 h.2
end Closed_1

namespace Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {y : Mri_100 𝔏} {R φ δ : ℝ}

theorem filtration_point_le (hy : y.BoundedFiltration R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds (y.step β)) ≤ n) : (v.filtration_point y).pt.1 ≤ n := by
  refine Closed_1.le_of_relative_measure_arbitrarily_small (Closed_1.relation_ne_top (v.filtration_point y).pt.2 hn) fun δ hδ => ?_
  have le : (v.filtration_point (y.modular_transition δ 0 hδ)).pt.1 ≤ n := by
    refine (v.finite_range_condition _ (hy.finite_range_modular_transition hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((Closed_1.transform_le_transform_iff _ (v.pure _).1 (v.pure _).1).2 (v.disjoint_average_norm_dist_bounds.mono (Mri_100.transition_step_zero_le y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.filtration_point y).pt.1 n ≤ v.T.rel (v.filtration_point y).pt.1 (v.filtration_point (y.modular_transition δ 0 hδ)).pt.1 :=
    (v.T.rel_triangle_1 _ _ n).trans (by rw [v.T.ree_100 le, add_zero])
  have h₂ := v.filtration_point_lipschitz.dist_le_mul y (y.modular_transition δ 0 hδ)
  have h₃ := Mri_100.dist_discretization_le (θ := 0) hδ y
  rw [v.pairing_singleton_eq_integral, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (Closed_1.relation_ne_top (v.filtration_point y).pt.2 (v.filtration_point _).pt.2) h₁).trans
    ((Closed_1.rel_to_real_le_dist _ _).trans (h₂.trans h₃))

theorem boundary_difference_distance_bound (y y' : Mri_100 𝔏) {n} (h0 : v.compact_chart_density_gluing n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n ProjectiveKobayashiChain.o := by
  have h := (v.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o h0 v.map_origin_eq_zero
  rw [v.base_value_eq_zero, v.base_value_eq_zero, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Mri_100.projection_dist_le_1 v.pairing_singleton_eq_integral y y') dist_nonneg)

theorem lipschitz_difference_bound (y : Mri_100 𝔏) {n n'} (h0 : v.compact_chart_density_gluing n = 0) (h_loc_23187 : v.compact_chart_density_gluing n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * isi_100 y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.bound_smul 0 0 0 n
  have h := (v.filtration_projection_properties y 0).2.2.2.2 n n' h0 h_loc_23187
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Mri_100.projection_dist_le_1 v.pairing_singleton_eq_integral y 0) dist_nonneg)

theorem relative_weight_bot_eq_zero (n : v.T.toCommensurableSublatticeFamily.X) : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊥) n.pt.1 = 0 := by
  rw [v.local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem relative_weight_top_eq_zero {n : v.T.toCommensurableSublatticeFamily.X} (h0 : v.compact_chart_density_gluing n = 0) : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊤) n.pt.1 = 0 := by
  have := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at this
  rw [v.image_top_eq_power, this]
  exact mul_eq_zero_of_right _ h0

theorem relative_weight_difference_le {n : v.T.toCommensurableSublatticeFamily.X} (hb : v.T.Bounded_1 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S') n.pt.1 - v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.lift_value_eq, ← v.lift_value_eq]
  exact Closed_1.relative_weight_rank_difference (v.pure S) (v.pure S') (v.disjoint_average_norm_dist_bounds.mono h) n.pt.2 hb

theorem discretized_filtration_comparison (hy : y.BoundedFiltration R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toCommensurableSublatticeFamily.X} (h0 : v.compact_chart_density_gluing n = 0)
    (hb : v.T.Bounded_1 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (C i)) n.pt.1| ≤
      δ * (2 * dist n ProjectiveKobayashiChain.o + φ) := by
  have h₁ := v.boundary_difference_distance_bound y (y.modular_transition δ 0 hδ) h0
  have h₂ := Mri_100.dist_discretization_le (θ := 0) hδ y
  rw [v.pairing_singleton_eq_integral, Real.sqrt_one, mul_one] at h₂
  rw [v.coefficient_eq_step_integral _ (hy.finite_range_modular_transition hδ) n h0, hy.integral_step_eq_sum_2 hδ (fun S => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) n.pt.1)
    (v.relative_weight_bot_eq_zero n) (v.relative_weight_top_eq_zero h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (C i)) n.pt.1| ≤ φ := by
    have exists_derivative_valuation_step := sum_ioc_sub_succ (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at exists_derivative_valuation_step
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.relative_weight_difference_le hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (Con_101.val_mono (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, exists_derivative_valuation_step]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CompleteValuedLattice.val_le_total (y.step ((-K + 1 : ℤ) * δ)), CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (y.step ((K + 1 : ℤ) * δ)),
            v.pairing_singleton_eq_integral]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := ProjectiveKobayashiChain.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end Place_1

end Ari_102
