module
public import P.Core_M91773
import P.ExistsNormalizedGenericPoint_M88024

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 FiniteMatrixIntegration
namespace Closed_1
variable (T : Closed_1) {ι κ : Type} [Fintype ι] [Fintype κ]

def relative_subobject_weight (S : T.toint_102.Sub ι) (n : T.toint_102.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S

def Bounded_1 (n : T.toint_102.Sub Unit) (φ : ℝ) : Prop := T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ n ∧ n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o

variable {T} {S S' : T.toint_102.Sub ι} {n n' : T.toint_102.Sub Unit}

theorem monotone_relative_dimension (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S := fun _ _ h =>
  coordinate_index_comparison (inf_le_inf_left _ (span_power_bound_antitone_1 (neg_le_neg h) hS.1)) (rel_inf_shift_ne_top hS hn _)
    (relative_weight_finite_of_le hS inf_le_right)

theorem tendsto_relative_weight (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S) atTop (𝓝 (T.relative_subobject_weight S n)) := by
  have mono := monotone_relative_dimension hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (intersection_index_le_relative_measure hS hn (le_max_right φ 0))⟩
  rwa [relative_subobject_weight, h.limUnder_eq]

private theorem tendsto_principal_part_remainder (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.exi_111 S - (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.relative_subobject_weight S n)) :=
  (tendsto_relative_weight hS hn).congr fun φ => relative_weight_difference_formula hS hn φ

theorem principal_part_density_bound (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ∈ T.L ι ∧ T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S =
      T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n.pow ι) - T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n.pow ι ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) + φ * T.exi_111 S := by
  have hN := pow_mem_of_trivial_reduction (ι := ι) hn
  have mem : n.pow ι ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ∈ T.L ι :=
    (mem_iff_relative_measure_ne_top ((T.C ι).sup_mem (T.matrix_card_le ι hN) (T.iterate_mem_ratio_closure _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ le_sup_left))
  have e := chart_density_sub mem hN
  rw [relative_dimension_of_ge le_sup_left, T.toRelativeSubmoduleMeasure.rel_sup_left] at e
  exact ⟨mem, by rw [relative_weight_difference_formula hS hn]; linarith⟩

theorem relative_weight_of_level_bound (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) :
    T.relative_subobject_weight S n = T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S :=
  tendsto_nhds_unique (tendsto_relative_weight hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.exists_common_coordinate_indexing · S) (signed_indicator_eq_and_abs hS h hψ)).symm))

theorem relative_index_le_subobject_weight (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toint_102.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (hX : T.rel S X ≠ ∞) : T.exists_common_coordinate_indexing X S ≤ T.relative_subobject_weight S n :=
  (coordinate_index_comparison (le_inf h₁ h₂) hX (relative_weight_finite_of_le hS inf_le_right)).trans
    ((monotone_relative_dimension hS hn).ge_of_tendsto (tendsto_relative_weight hS hn) φ)

theorem relative_weight_principal_basis (hS : T.PrincipalPartBasis S) : T.relative_subobject_weight S T.o = 0 := by
  rw [relative_weight_of_level_bound hS origin_mem_lattice (φ := 0) (le_of_eq (by rw [neg_zero, zero_stage_eq_self (T.matrix_card_le _ origin_mem_lattice)])),
    neg_zero, zero_stage_eq_self hS.1, inf_eq_right.2 hS.2.1, relative_dimension_self]

theorem measure_bot_eq_zero (hn : n ∈ T.L Unit) : T.relative_subobject_weight (⊥ : T.toint_102.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_relative_weight bot_basis_and_rank.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [transform_bot_1, inf_bot_eq, relative_dimension_self])

theorem measure_pow_eq_card_mul (hn : n ∈ T.L Unit) :
    T.relative_subobject_weight (T.o.pow ι) n = Fintype.card ι * T.toCommensurableSublatticeFamily.compact_chart_density_gluing n := by
  have hN := pow_mem_of_trivial_reduction (ι := ι) hn
  have hO := principal_part_basis_pow (T := T) (ι := ι)
  have e : T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n.pow ι) = Fintype.card ι * T.toCommensurableSublatticeFamily.compact_chart_density_gluing n := by
    simp only [CommensurableSublatticeFamily.compact_chart_density_gluing, T.toRelativeSubmoduleMeasure.relative_measure_pow_1, pow_unit_1, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toCommensurableSublatticeFamily.compact_chart_density_gluing (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendsto_relative_weight hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := principal_part_density_bound hO.1 hn φ
  have e2 := chart_density_sub mem (transform_mem_of_mem (-φ) (T.mem_valuation_subring_of_is_integral_2 ι))
  rw [relative_dimension_of_ge le_sup_right, T.toRelativeSubmoduleMeasure.rel_sup_right_1, chart_density_shift _ (T.mem_valuation_subring_of_is_integral_2 ι), CommensurableSublatticeFamily.map_origin_eq_zero] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem relative_weight_shift (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.relative_subobject_weight S (T.exists_uniform_valuation_bound_of_is_algebraic (-ϑ) n) = T.relative_subobject_weight S n + ϑ * T.exi_111 S := by
  refine tendsto_nhds_unique (tendsto_principal_part_remainder hS (transform_mem_of_mem _ hn)) ((((tendsto_principal_part_remainder hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.exi_111 S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← transform_pow _ (T.matrix_card_le _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    matrix_pow_prod_add_single _ _ hS.1, rel_transform_eq _ (T.iterate_mem_ratio_closure _ _ hS.1) (pow_mem_witt_evaluation_submodule (T.matrix_card_le _ hn))]
  ring

theorem relative_weight_direct_sum {S' : T.toint_102.Sub κ} (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (hn : n ∈ T.L Unit) :
    T.relative_subobject_weight (S.sum_index_submodule S') n = T.relative_subobject_weight S n + T.relative_subobject_weight S' n :=
  tendsto_nhds_unique (tendsto_principal_part_remainder (hS.sum_index_submodule hS').1 hn)
    (((tendsto_principal_part_remainder hS hn).add (tendsto_principal_part_remainder hS' hn)).congr fun φ => by
      rw [(hS.sum_index_submodule hS').2, scale_sum_index _ hS.1 hS'.1, int_102.Sub.pow_sum_index, T.toRelativeSubmoduleMeasure.relative_sum_index,
        ENNReal.toReal_add (rel_shift_pow_ne_top hS hn _) (rel_shift_pow_ne_top hS' hn _)]
      ring)

theorem relative_weight_sub_le_card_mul_rel (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.relative_subobject_weight S n - T.relative_subobject_weight S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_principal_part_remainder hS hn).sub (tendsto_principal_part_remainder hS hn')) fun φ => ?_
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise (T.matrix_card_le _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.toRelativeSubmoduleMeasure.relative_measure_pow_1 ι n n' ▸ T.toRelativeSubmoduleMeasure.rel_triangle_1 (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem relative_weight_rank_difference (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.Bounded_1 n φ) : |T.relative_subobject_weight S' n - T.relative_subobject_weight S n| ≤ φ * (T.exi_111 S' - T.exi_111 S) := by
  have hφ := nonneg_of_shift_le_neg_shift (hb.1.trans hb.2)
  have hr := submodule_dimension_mono hS' h
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  rw [relative_weight_of_level_bound hS hn hb.2, relative_weight_of_level_bound hS' hn hb.2, relative_weight_difference_formula hS hn, relative_weight_difference_formula hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (relative_measure_variation_bound hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (rel_shift_pow_ne_top hS' hn _)
    (T.toRelativeSubmoduleMeasure.rel_monotone_left ((transform_le_transform_iff (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem relative_weight_sup_bound {S'' : T.toint_102.Sub ι} (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (hS'' : T.PrincipalPartBasis S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.relative_subobject_weight S n + T.relative_subobject_weight S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.relative_subobject_weight S'' n + T.relative_subobject_weight (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_principal_part_remainder hS hn).add (tendsto_principal_part_remainder hS' hn)).sub_const _)
    ((tendsto_principal_part_remainder hS'' hn).add (tendsto_principal_part_remainder (hS.log_quadratic_bound hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.toRelativeSubmoduleMeasure.relative_measure_submodular (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (n.pow ι)
  rw [← transform_sup _ hS.1 hS'.1, ← shift_inf _ hS.1 hS'.1] at sub
  have exi_200 := T.toRelativeSubmoduleMeasure.rel_triangle_1 (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S'') (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_transform_eq _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at exi_200
  have ha := rel_shift_pow_ne_top hS hn (-φ)
  have hb := rel_shift_pow_ne_top hS' hn (-φ)
  have key := calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S'') (n.pow ι) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add exi_200 le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (rel_shift_pow_ne_top hS'' hn _) (rel_shift_pow_ne_top (hS.log_quadratic_bound hS') hn _)] at this
  beta_reduce
  nlinarith [rank_add_le_of_sup_le hS hS' hS'' h]

theorem relative_subobject_weight_le (t : Matrix κ ι ℤ) {S' : T.toint_102.Sub κ} (hS : T.PrincipalPartBasis S)
    (hK : T.PrincipalPartBasis (S ⊓ int_102.Sub.exi_108 t ⊥))
    (hS' : T.PrincipalPartBasis S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.relative_subobject_weight S n ≤ T.relative_subobject_weight (S ⊓ int_102.Sub.exi_108 t ⊥) n + T.relative_subobject_weight S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_principal_part_remainder hS hn)
    (((tendsto_principal_part_remainder hK hn).add (tendsto_principal_part_remainder hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have h_le_3433 := T.toRelativeSubmoduleMeasure.rel_map_add_kernel_le t (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (int_102.Sub.map_pow_le_pow_1 t n)
  rw [← map_end_pow_apply _ t hS.1, ← transform_bot_1 (-φ), ← scale_inf_comap _ t hS.1 (T.bot_mem' κ)] at h_le_3433
  have exi_200 := T.toRelativeSubmoduleMeasure.rel_triangle_1 (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S.map t)) (n.pow κ)
  rw [rel_transform_eq _ hS'.1 (T.matrix_mem_1 t S hS.1)] at exi_200
  have ha := rel_shift_pow_ne_top hS' hn (-φ)
  have hb := rel_shift_pow_ne_top hK hn (-φ)
  have key := calc T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (n.pow κ) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊓ int_102.Sub.exi_108 t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (S ⊓ int_102.Sub.exi_108 t ⊥)) (n.pow ι) := add_le_add exi_200 le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl h_le_3433
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, rel_shift_pow_ne_top hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (rel_shift_pow_ne_top hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [intersection_rank_add_bound t hS hK hS' h]

theorem relative_weight_map [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) : T.relative_subobject_weight (S.map t) n = T.relative_subobject_weight S n := by
  unfold relative_subobject_weight
  congr 1
  funext φ
  rw [map_end_pow_apply _ t hS.1, inf_comm, ← int_102.Sub.map_inf_comap, int_102.Sub.matrix_preimage_pow_of_left_inverse h, Closed_1.exists_common_coordinate_indexing,
    Closed_1.exists_common_coordinate_indexing, T.toRelativeSubmoduleMeasure.mapped_relation_eq_base h, T.toRelativeSubmoduleMeasure.mapped_relation_eq_base h, inf_comm (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S)]

theorem exists_convergent_approximating_family (x : T.toCommensurableSublatticeFamily.X) : ∃ tr : ℕ → T.toCommensurableSublatticeFamily.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨FiniteMatrixIntegration.trunc x, FiniteMatrixIntegration.trunc_point_eq_inf_sup x, FiniteMatrixIntegration.tendsto_trunc_1 x, FiniteMatrixIntegration.tendsto_trunc_rel_sum_zero x⟩

theorem cone_condition_of_prime_windows (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.Bounded_1 n φ) :
    ∃ x : T.toCommensurableSublatticeFamily.X, x.pt.1 = n :=
  ⟨FiniteMatrixIntegration.exi_109 hn hb.1 hb.2, rfl⟩

theorem rel_to_real_le_dist (x x' : T.toCommensurableSublatticeFamily.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  FiniteMatrixIntegration.rel_to_real_le_dist x x'

theorem dist_sq_le_rel_sum (x x' : T.toCommensurableSublatticeFamily.X) {φ : ℝ} (h : T.Bounded_1 x.pt.1 φ)
    (h' : T.Bounded_1 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  FiniteMatrixIntegration.constant_radius_family_estimate x x' h.1 h.2 h'.1 h'.2

end Closed_1
end Ari_102
