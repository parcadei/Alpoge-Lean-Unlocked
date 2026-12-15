module
public import P.ExistsUniformValuationBoundOfIsAlgebra_M24274
public import P.DistPairedCoordinates_M98918
public import P.ShiftedLatticeValuationIntegrable_M41972

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100 Mri_100
namespace Closed_1
namespace LatticeSubobjectRepresentation
variable {T : Closed_1}

theorem chart_density_add {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (A ⊔ B) + T.toCommensurableSublatticeFamily.compact_chart_density_gluing (A ⊓ B) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing A + T.toCommensurableSublatticeFamily.compact_chart_density_gluing B :=
  T.toCommensurableSublatticeFamily.sup_inf_measure_identity ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_chart_difference_le_dist (F G : T.toCommensurableSublatticeFamily.X) : |T.toCommensurableSublatticeFamily.compact_chart_density_gluing F.pt.1 - T.toCommensurableSublatticeFamily.compact_chart_density_gluing G.pt.1| ≤ dist F G := by
  have h := (Con_101.abs_val_sub_le_controlled_product F.pt G.pt).trans (ProjectiveKobayashiChain.log_estimate_of_parameter_bounds F G)
  rwa [rank_unit_eq_one, Real.sqrt_one, one_mul] at h

theorem relative_weight_sub_le_dist {S : T.Sub Unit} (hS : T.PrincipalPartBasis S) (F G : T.toCommensurableSublatticeFamily.X) :
    |T.relative_subobject_weight S F.pt.1 - T.relative_subobject_weight S G.pt.1| ≤ dist F G := by
  have h₁ := T.relative_weight_sub_le_card_mul_rel hS F.pt.2 G.pt.2
  have h₂ := T.relative_weight_sub_le_card_mul_rel hS G.pt.2 F.pt.2
  have d₁ := T.rel_to_real_le_dist F G
  have d₂ := T.rel_to_real_le_dist G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem relative_weight_at_origin_eq_density {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.relative_subobject_weight T.o n = T.toCommensurableSublatticeFamily.compact_chart_density_gluing n := by
  simpa [pow_unit_1] using T.measure_pow_eq_card_mul (ι := Unit) hn

theorem origin_bounded_of_nonneg {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded_1 T.o φ := by
  refine ⟨T.ackermann_iterate_bound φ hφ _ base_mem_unit, ?_⟩
  have h := T.ackermann_iterate_bound φ hφ _ (T.iterate_mem_ratio_closure (-φ) _ base_mem_unit)
  have e := translate_neg_translate_3 (T := T) base_mem_unit (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem filtration_inf_eq {S : T.Sub Unit} (hS : T.PrincipalPartBasis S) {φ M : ℝ} (h : φ ≤ M) :
    T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit_1] at e
  have e' := congrArg (T.exists_uniform_valuation_bound_of_is_algebraic (-M)) e
  rwa [shift_inf _ hS.1 (T.iterate_mem_ratio_closure _ _ base_mem_unit), ← matrix_pow_prod_add_single _ _ base_mem_unit, ← matrix_pow_prod_add_single _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem principal_part_comparison_bound {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.PrincipalPartBasis S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.Bounded_1 n φ) (hM : φ ≤ M) (low : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ≤ G)
    (high : G ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ G) = T.relative_subobject_weight S n + (T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ G ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) - φ * T.exi_111 S) := by
  obtain ⟨hL, hidx⟩ := T.principal_part_density_bound hS hn φ
  have hb' := T.relative_weight_of_level_bound hS hn hb.2
  rw [pow_unit_1] at hL hidx hb'
  have hD : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, filtration_inf_eq hS hM])
  have key : (n ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) ⊓ G = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ G ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ G ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := chart_density_add hn hG
  have m₂ := chart_density_add hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] {P : T.LatticeSubobjectRepresentation 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem curve_subobject_condition.intersection_weight_eq_relative_weight (h : P.curve_subobject_condition s G) (hs : FiniteLeftStepFunction s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded_1 n φ) (e : s (-φ) = s φ) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ G) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.o ⊓ G) = T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.exists_common_small_range_bound
  have hS := P.pure (s φ)
  have up : G ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + R)) (P.disjoint_average_norm_dist_bounds (s φ)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := h.valuation_subring_le_of_center_le fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) base_mem_unit).2 (P.average_distance_le_annihilator_bound _)).trans ?_)
      exact span_power_bound_antitone_1 (by linarith) base_mem_unit
    have le : P.disjoint_average_norm_dist_bounds (s β) ≤ P.disjoint_average_norm_dist_bounds (s φ) := P.disjoint_average_norm_dist_bounds.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) hS.1).2 le).trans (span_power_bound_antitone_1 (by linarith) hS.1))
    · rw [hi β (by linarith), P.local_image_bot, transform_bot_1]
      exact bot_le
  have e₁ := principal_part_comparison_bound hS (h.mem_of_finite_left_step hs) hn hb (by linarith) (h.le φ) up
  have e₂ := principal_part_comparison_bound hS (h.mem_of_finite_left_step hs) origin_mem_unit_family (origin_bounded_of_nonneg hφ) (by linarith) (h.le φ) up
  rw [T.relative_weight_principal_basis hS] at e₂
  linarith

variable (P) in
def filtration_subobject_value (y : Mri_100 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds (y.step β)) n - if β < 0 then T.toCommensurableSublatticeFamily.compact_chart_density_gluing n else 0

theorem filtration_value_eq_zero_of_step {y : Mri_100 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.filtration_subobject_value y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [filtration_subobject_value, e, P.image_top_eq_power, relative_weight_at_origin_eq_density hn, ite_eq_left hβ, sub_self]
  · rw [filtration_subobject_value, e, P.local_image_bot, T.measure_bot_eq_zero hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : Mri_100 𝔏} {F : T.toCommensurableSublatticeFamily.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toCommensurableSublatticeFamily.X} {c : ℝ}

private theorem measurable_comp_finite_step_1 (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ wed_100 => indicator_of_notMem (fun h => wed_100 h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem integrable_filtration_subobject_value (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.filtration_subobject_value y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_left_step_of_finite_range hy).exists_common_small_range_bound
  have mea_102 : Measurable (P.filtration_subobject_value y n) := (measurable_comp_finite_step_1 hy fun v => T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ β, ‖P.filtration_subobject_value y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds v) n| + |T.toCommensurableSublatticeFamily.compact_chart_density_gluing n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toCommensurableSublatticeFamily.compact_chart_density_gluing n else 0)| ≤ |T.toCommensurableSublatticeFamily.compact_chart_density_gluing n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne mea_102.aestronglyMeasurable
    (Eventually.of_forall norm_sq_mul_pow_le_sum_of_squares)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact filtration_value_eq_zero_of_step hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact filtration_value_eq_zero_of_step hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def exists_continuous_polynomial_divided_difference (F H : T.toCommensurableSublatticeFamily.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val ((ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt ⊓ ShiftedValuedLattice.shift β F.pt) -
    if 0 < β then val H.pt - val (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt else 0

private theorem measurable_comparison (F H : T.toCommensurableSublatticeFamily.X) : Measurable (exists_continuous_polynomial_divided_difference F H) := by
  have m : ∀ A : T.toCommensurableSublatticeFamily.X, Measurable fun β => val (A.pt ⊓ ShiftedValuedLattice.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ ShiftedValuedLattice.shift β F.pt) from
      fun a b h => Con_101.val_mono (inf_le_inf_left _ (F.monotone_shift_1 h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem abs_comparison_le_twice_dist (F H : T.toCommensurableSublatticeFamily.X) (β : ℝ) : |exists_continuous_polynomial_divided_difference F H β| ≤ 2 * dist H ProjectiveKobayashiChain.o := by
  have d := ProjectiveKobayashiChain.log_estimate_of_parameter_bounds H ProjectiveKobayashiChain.o
  rw [rank_unit_eq_one, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((Con_101.abs_val_sub_le_controlled_product _ _).trans (Con_101.controlled_product_inf_le_1 _ _ _)).trans d :
    |val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val ((ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt ⊓ ShiftedValuedLattice.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((Con_101.abs_val_sub_le_controlled_product H.pt (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt).trans d)
  rw [exists_continuous_polynomial_divided_difference]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem curve_distance_eq_integral (h₀ : γ 0 = ProjectiveKobayashiChain.o) (H : T.toCommensurableSublatticeFamily.X) {t : ℝ≥0} (ht : 0 < t) :
    Had_100.curve_distance γ H t = ∫ a, exists_continuous_polynomial_divided_difference (γ t) H (-t * a) := by
  have e : (dist (γ t) ProjectiveKobayashiChain.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, exists_continuous_polynomial_divided_difference (γ t) H β :=
    ProjectiveKobayashiChain.shifted_lattice_valuation_difference (γ t) H ProjectiveKobayashiChain.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (exists_continuous_polynomial_divided_difference (γ t) H), ← e, Had_100.curve_distance, h₀, dist_comm ProjectiveKobayashiChain.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem chart_density_inf_eq (A F : T.toCommensurableSublatticeFamily.X) (r : ℝ) :
    val (A.pt ⊓ ShiftedValuedLattice.shift r F.pt) = T.toCommensurableSublatticeFamily.compact_chart_density_gluing (A.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-r) F.pt.1) := by
  rw [← shift_val]
  rfl

private theorem step_stable_of_equal_neighbors (hy : (range y.step).Finite) (h : P.curve_subobject_condition (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toCommensurableSublatticeFamily.X} (hφ : 0 ≤ φ) (hb : T.Bounded_1 H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    exists_continuous_polynomial_divided_difference F H (-ξ * a) = P.filtration_subobject_value y H.pt.1 a := by
  have hs : FiniteLeftStepFunction (ξ • y).step := finite_left_step_of_finite_range (finite_range_step_smul hy ξ)
  have h_loc_11991 : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_bounds hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.exists_uniform_valuation_bound_of_is_algebraic hs (-(ξ * a))).intersection_weight_eq_relative_weight (hs.fg_adjoin_and_is_transcendence_basis _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have wed_100 : val (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt = 0 := ShiftedValuedLattice.eval_section_le_sum
  rw [exists_continuous_polynomial_divided_difference, filtration_subobject_value, chart_density_inf_eq, chart_density_inf_eq, base_point_val, wed_100, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem modular_entry_eq_integral (hy : (range y.step).Finite) (h : ∀ ξ, P.curve_subobject_condition (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = ProjectiveKobayashiChain.o) (H : T.toCommensurableSublatticeFamily.X) (hφ : 0 ≤ φ) (hb : T.Bounded_1 H.pt.1 φ) :
    modular_matrix_entry γ H = ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_left_step_of_finite_range hy).exists_common_small_range_bound
  refine Had_100.matrix_entry_eq_curve_limit (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => exists_continuous_polynomial_divided_difference (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H ProjectiveKobayashiChain.o)
    (.of_forall fun t => ((measurable_comparison (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (curve_distance_eq_integral h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact abs_comparison_le_twice_dist _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [step_stable_of_equal_neighbors hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), filtration_value_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [step_stable_of_equal_neighbors hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), filtration_value_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [step_ae_locally_constant hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (step_stable_of_equal_neighbors hy (h t) ht hφ hb h₁ h₂).symm

private theorem continuous_filtration_integral (hy : (range y.step).Finite) :
    Continuous fun H : T.toCommensurableSublatticeFamily.X => ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (finite_left_step_of_finite_range hy).exists_common_small_range_bound
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_filtration_subobject_value hy H.pt.2) (integrable_filtration_subobject_value hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.filtration_subobject_value y H.pt.1 β - P.filtration_subobject_value y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, filtration_subobject_value, filtration_subobject_value]
      have a₁ := abs_le.1 (relative_weight_sub_le_dist (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (abs_chart_difference_le_dist H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [filtration_value_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        filtration_value_eq_zero_of_step H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [filtration_value_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        filtration_value_eq_zero_of_step H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem matrix_entry_eq_integral (hy : (range y.step).Finite) (h : ∀ ξ, P.curve_subobject_condition (ξ • y).step (γ ξ).pt.1)
    (difference_eq_sum_self_pairings : curve_growth_condition_1 γ c) (h₀ : γ 0 = ProjectiveKobayashiChain.o) (H : T.toCommensurableSublatticeFamily.X) : modular_matrix_entry γ H = ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨tr, trace_bound_of_entry_bounds, lim, -⟩ := T.exists_convergent_approximating_family H
  have exists_uniform_lattice_bound_1 : ∀ k : ℕ, T.Bounded_1 (tr k).pt.1 k := fun k => by
    rw [trace_bound_of_entry_bounds k]
    exact ⟨le_sup_right, sup_le inf_le_right (span_power_bound_antitone_1 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) base_mem_unit)⟩
  exact tendsto_nhds_unique (((difference_eq_sum_self_pairings.continuous_modular_matrix_entry.tendsto H).comp lim).congr fun k =>
    modular_entry_eq_integral hy h h₀ (tr k) (Nat.cast_nonneg k) (exists_uniform_lattice_bound_1 k)) (((continuous_filtration_integral hy).tendsto H).comp lim)

end LatticeSubobjectRepresentation
end Closed_1
end Ari_102
