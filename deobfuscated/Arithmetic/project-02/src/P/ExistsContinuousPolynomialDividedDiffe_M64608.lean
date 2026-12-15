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
  CommensurableSublatticeFamily.sup_inf_measure_identity (N := T.toCommensurableSublatticeFamily) ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_chart_difference_le_dist (F G : T.toCommensurableSublatticeFamily.X) : |T.toCommensurableSublatticeFamily.compact_chart_density_gluing F.pt.1 - T.toCommensurableSublatticeFamily.compact_chart_density_gluing G.pt.1| ≤ dist F G := by
  have h := (Con_101.abs_val_sub_le_controlled_product F.pt G.pt).trans (ProjectiveKobayashiChain.log_estimate_of_parameter_bounds F G)
  rwa [rank_unit_eq_one, Real.sqrt_one, one_mul] at h

theorem relative_weight_sub_le_dist {S : T.Sub Unit} (hS : T.PrincipalPartBasis S) (F G : T.toCommensurableSublatticeFamily.X) :
    |T.relative_subobject_weight S F.pt.1 - T.relative_subobject_weight S G.pt.1| ≤ dist F G := by
  have h₁ := relative_weight_sub_le_card_mul_rel hS F.pt.2 G.pt.2
  have h₂ := relative_weight_sub_le_card_mul_rel hS G.pt.2 F.pt.2
  have h₃ := rel_to_real_le_dist F G
  have h₄ := rel_to_real_le_dist G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem relative_weight_at_origin_eq_density {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.relative_subobject_weight T.o n = T.toCommensurableSublatticeFamily.compact_chart_density_gluing n := by
  simpa [pow_unit_1] using measure_pow_eq_card_mul (ι := Unit) hn

theorem origin_bounded_of_nonneg {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded_1 T.o φ :=
  ⟨T.ackermann_iterate_bound φ hφ _ base_mem_unit, (zero_stage_eq_self base_mem_unit).ge.trans (span_power_bound_antitone_1 (neg_nonpos.2 hφ) base_mem_unit)⟩

theorem filtration_inf_eq {S : T.Sub Unit} (hS : T.PrincipalPartBasis S) {φ M : ℝ} (h : φ ≤ M) :
    T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit_1] at pure
  rw [show -φ = -M + (M - φ) by ring, matrix_pow_prod_add_single _ _ base_mem_unit, matrix_pow_prod_add_single _ _ hS.1,
    ← shift_inf _ hS.1 (T.iterate_mem_ratio_closure _ _ base_mem_unit), pure]

private theorem principal_part_comparison_bound {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.PrincipalPartBasis S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.Bounded_1 n φ) (hM : φ ≤ M) (low : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ≤ G) (high : G ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ G) = T.relative_subobject_weight S n + (T.toCommensurableSublatticeFamily.compact_chart_density_gluing (G ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) +
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) - φ * T.exi_111 S) := by
  have hE : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ∈ T.L Unit := transform_mem_of_mem φ origin_mem_unit_family
  have hW : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ∈ T.L Unit := by
    simpa only [pow_unit_1] using T.matrix_mem φ _ (T.iterate_mem_ratio_closure (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o = n ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic (-M) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, filtration_inf_eq hS hM]
  have h₁ := chart_density_add ((T.L Unit).inf_mem hn hG) hE
  have h₂ := chart_density_add hn hW
  have h₃ := (principal_part_density_bound hS hn φ).2
  rw [← relative_weight_of_level_bound hS hn hb.2, pow_unit_1] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] {P : T.LatticeSubobjectRepresentation 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem curve_subobject_condition.intersection_weight_eq_relative_weight (h : P.curve_subobject_condition s G) (hs : FiniteLeftStepFunction s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded_1 n φ) (e : s (-φ) = s φ) :
    T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ G) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.o ⊓ G) = T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.exists_common_small_range_bound
  have high : G ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(R + φ)) (P.disjoint_average_norm_dist_bounds (s φ)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o := h.valuation_subring_le_of_center_le fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) base_mem_unit).2 (P.average_distance_le_annihilator_bound _)).trans
        (span_power_bound_antitone_1 (by linarith) base_mem_unit)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((transform_le_transform_iff _ (P.invariant_family_of_coefficient_bounds _) (P.invariant_family_of_coefficient_bounds _)).2 (P.disjoint_average_norm_dist_bounds.monotone (e ▸ hs.anti h₁))).trans
        (span_power_bound_antitone_1 (by linarith) (P.invariant_family_of_coefficient_bounds _))).trans le_sup_left
    · rw [top β h₂, P.local_image_bot, transform_bot_1]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [principal_part_comparison_bound (P.pure _) (h.mem_of_finite_left_step hs) hn hb hM (h.le φ) high,
    principal_part_comparison_bound (P.pure _) (h.mem_of_finite_left_step hs) origin_mem_unit_family (origin_bounded_of_nonneg hφ) hM (h.le φ) high, relative_weight_principal_basis (P.pure _)]
  ring

variable (P) in
def filtration_subobject_value (y : Mri_100 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds (y.step β)) n - if β < 0 then T.toCommensurableSublatticeFamily.compact_chart_density_gluing n else 0

theorem filtration_value_eq_zero_of_step {y : Mri_100 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.filtration_subobject_value y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [filtration_subobject_value, h₂, P.image_top_eq_power, relative_weight_at_origin_eq_density hn, ite_eq_left h₁, sub_self]
  · rw [filtration_subobject_value, h₂, P.local_image_bot, measure_bot_eq_zero hn, ite_eq_right h₁.not_gt, sub_self]

private def cell_scale_weight (F : T.toCommensurableSublatticeFamily.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (ξ * a) F.pt.1) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (T.o ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (ξ * a) F.pt.1) -
    if a < 0 then T.toCommensurableSublatticeFamily.compact_chart_density_gluing n else 0

private theorem dist_sq_difference_eq_weight_integral (F H : T.toCommensurableSublatticeFamily.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist ProjectiveKobayashiChain.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, cell_scale_weight F H.pt.1 ξ a := by
  have h_loc_11991 : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
    val ((ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt else 0) (-ξ)
  rw [← ProjectiveKobayashiChain.shifted_lattice_valuation_difference, inv_neg, abs_neg, abs_of_pos (inv_pos.2 h_loc_11991), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h h_loc_11991.le, mul_neg_of_pos_of_neg h_loc_11991⟩
  have base : val (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt = 0 := ShiftedValuedLattice.eval_section_le_sum
  have shift : T.exists_uniform_valuation_bound_of_is_algebraic (ξ * a) F.pt.1 = (ShiftedValuedLattice.shift (-ξ * a) F.pt).1 := by rw [shift_val, neg_mul, neg_neg]
  simp only [cell_scale_weight, sign, base, sub_zero, shift, ← base_point_val]
  rfl

private theorem integral_coordinate_bound_3 (F : T.toCommensurableSublatticeFamily.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (cell_scale_weight F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (m ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (ξ * a) F.pt.1) := fun m hm a b h =>
    chart_density_mono ((T.L Unit).inf_mem hm (transform_mem_of_mem _ F.pt.2)) ((T.L Unit).inf_mem hm (transform_mem_of_mem _ F.pt.2))
      (inf_le_inf_left m (span_power_bound_antitone_1 (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.matrix_card_le _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ origin_mem_unit_family).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem abs_cell_weight_difference_bound (F H : T.toCommensurableSublatticeFamily.X) (ξ : ℝ≥0) (a : ℝ) :
    |cell_scale_weight F H.pt.1 ξ a| ≤ 2 * dist H ProjectiveKobayashiChain.o := by
  have h₁ := (Con_101.abs_val_sub_le_controlled_product _ _).trans ((Con_101.controlled_product_inf_le_1 H.pt (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt
    ⟨_, transform_mem_of_mem (ξ * a) F.pt.2⟩).trans (ProjectiveKobayashiChain.log_estimate_of_parameter_bounds H ProjectiveKobayashiChain.o))
  have h₂ := abs_chart_difference_le_dist H ProjectiveKobayashiChain.o
  rw [rank_unit_eq_one, Real.sqrt_one, one_mul] at h₁
  rw [show T.toCommensurableSublatticeFamily.compact_chart_density_gluing (ProjectiveKobayashiChain.o : T.toCommensurableSublatticeFamily.X).pt.1 = 0 from T.toCommensurableSublatticeFamily.map_origin_eq_zero Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toCommensurableSublatticeFamily.compact_chart_density_gluing H.pt.1 else 0| ≤ dist H ProjectiveKobayashiChain.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [cell_scale_weight, ← base_point_val, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : Mri_100 𝔏} {F : T.toCommensurableSublatticeFamily.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem step_stable_of_endpoint_eq (hy : (range y.step).Finite) (h : P.curve_subobject_condition (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.Bounded_1 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : cell_scale_weight F n ξ a = P.filtration_subobject_value y n a := by
  have h_loc_11991 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := finite_left_step_of_finite_range (finite_range_step_smul hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_bounds hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.exists_uniform_valuation_bound_of_is_algebraic hs (-(ξ * a))).intersection_weight_eq_relative_weight (hs.fg_adjoin_and_is_transcendence_basis _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [cell_scale_weight, this, filtration_subobject_value]

variable {γ : ℝ≥0 → T.toCommensurableSublatticeFamily.X} {c : ℝ}

private theorem modular_entry_eq_integral (hy : (range y.step).Finite) (h : ∀ ξ, P.curve_subobject_condition (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = ProjectiveKobayashiChain.o) (H : T.toCommensurableSublatticeFamily.X) (hφ : 0 ≤ φ) (hb : T.Bounded_1 H.pt.1 φ) :
    modular_matrix_entry γ H = ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (finite_left_step_of_finite_range hy).exists_common_small_range_bound
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine matrix_entry_eq_curve_limit (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => cell_scale_weight (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H ProjectiveKobayashiChain.o)
    (.of_forall fun ξ => (integral_coordinate_bound_3 _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [curve_distance, h₀, dist_sq_difference_eq_weight_integral _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact abs_cell_weight_difference_bound _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [step_stable_of_endpoint_eq hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), filtration_value_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [step_stable_of_endpoint_eq hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), filtration_value_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [step_ae_locally_constant hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (step_stable_of_endpoint_eq hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_filtration_subobject_value (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.filtration_subobject_value y n) := by
  have int := integrable_comp_step_1 hy (fun S => T.relative_subobject_weight (P.disjoint_average_norm_dist_bounds S) n - val S * T.toCommensurableSublatticeFamily.compact_chart_density_gluing n)
    (by rw [P.local_image_bot, measure_bot_eq_zero hn, CompleteValuedLattice.val_bot, zero_mul, sub_self])
    (by rw [P.image_top_eq_power, relative_weight_at_origin_eq_density hn, ← paired_integrals_eq_diagonal, P.pairing_singleton_eq_integral, one_mul, sub_self])
  refine (int.add ((finite_left_step_of_finite_range hy).integrable_of_polynomial_growth.mul_const (T.toCommensurableSublatticeFamily.compact_chart_density_gluing n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, norm_kronecker_eq_mul, filtration_subobject_value, P.pairing_singleton_eq_integral]
  split_ifs <;> ring

private theorem continuous_filtration_integral (hy : (range y.step).Finite) :
    Continuous fun H : T.toCommensurableSublatticeFamily.X => ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (finite_left_step_of_finite_range hy).exists_common_small_range_bound
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_filtration_subobject_value hy H.pt.2) (integrable_filtration_subobject_value hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (relative_weight_sub_le_dist (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (abs_chart_difference_le_dist H H')
      rw [indicator_of_mem hβ, filtration_subobject_value, filtration_subobject_value, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, filtration_value_eq_zero_of_step H.pt.2 off, filtration_value_eq_zero_of_step H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem matrix_entry_eq_integral (hy : (range y.step).Finite) (h : ∀ ξ, P.curve_subobject_condition (ξ • y).step (γ ξ).pt.1)
    (difference_eq_sum_self_pairings : curve_growth_condition_1 γ c) (h₀ : γ 0 = ProjectiveKobayashiChain.o) (H : T.toCommensurableSublatticeFamily.X) : modular_matrix_entry γ H = ∫ β, P.filtration_subobject_value y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := exists_convergent_approximating_family H
  refine tendsto_nhds_unique ((difference_eq_sum_self_pairings.continuous_modular_matrix_entry.tendsto H).comp lim)
    ((((continuous_filtration_integral hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := origin_bounded_of_nonneg (T := T) (Nat.cast_nonneg φ)
  refine (modular_entry_eq_integral hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end LatticeSubobjectRepresentation
end Closed_1
end Ari_102
