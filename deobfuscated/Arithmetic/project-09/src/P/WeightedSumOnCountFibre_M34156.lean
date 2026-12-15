module

public import P.FlatConditionTranspose_M11185
import P.SquareCornerBounds_M24769

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def difference_eq_sum_self_pairings (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev MonotoneSubspacePair.weighted_sum_on_count_fibre {r : FinitelyGeneratedRelAlgClosedBase E E} (ρ : MonotoneSubspacePair r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.mat_100 ⟨0, 0⟩ (difference_eq_sum_self_pairings a.c e) a.h b

namespace MonotoneSubspacePair
variable {r : FinitelyGeneratedRelAlgClosedBase E E} (ρ : MonotoneSubspacePair r)

private theorem absolute_value_parts_le_one (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.weighted_sum_on_count_fibre e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.is_glb_ray_sup _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem le_weighted_fibre {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.weighted_sum_on_count_fibre e b a :=
  (ρ.is_glb_ray_sup _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem base_le_weighted_fibre (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.weighted_sum_on_count_fibre e b a :=
  ρ.le_weighted_fibre fun _ _ => le_sup_right

private theorem weighted_fibre_le_sup (e : E) (b : ℝ) (a : Tag E) : ρ.weighted_sum_on_count_fibre e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.absolute_value_parts_le_one e b a le_rfl

private theorem weighted_fibre_le (e : E) (b : ℝ) (a : Tag E) :
    ρ.weighted_sum_on_count_fibre e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.absolute_value_parts_le_one e b a zero_le_one

private theorem fiber_weight_antitone (e : E) (a : Tag E) : Antitone fun b => ρ.weighted_sum_on_count_fibre e b a :=
  fun _ _ hb => ρ.local_mean_square_mono _ _ le_rfl hb

private theorem weighted_fibre_distance_ne_top (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.weighted_sum_on_count_fibre e b a) (ρ.weighted_sum_on_count_fibre e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.integral_criterion_of_unit_scaling (ρ.weighted_fibre_le_sup e b a) (ρ.base_le_weighted_fibre e b' a))
  rw [ρ.M.rel_sup_right_1, ρ.eval_relations_eq_zero_iff]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem low_const_unit (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem coordinate_le_high {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end MonotoneSubspacePair

namespace MatrixNormConvexity
variable {r : FinitelyGeneratedRelAlgClosedBase E E} (h : MatrixNormConvexity r) (ρ : MonotoneSubspacePair r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem trace_error_le_exponential (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.eval_relations_eq_zero_iff, h.gauge_eq_exp_sq_dist]

private theorem residue_filtration_step {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.SquareCornerBounds l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [RelativeSubmoduleMeasure.SquareCornerBounds, h.trace_error_le_exponential ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem corner_bounds_inf (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.SquareCornerBounds atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨difference_eq_sum_self_pairings a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .corner_bounds_finset_inf fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = difference_eq_sum_self_pairings a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, difference_eq_sum_self_pairings]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.upper_lattice_intersection_bound ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.low_const_unit] at hC
  have hK : ρ.M.SquareCornerBounds atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨difference_eq_sum_self_pairings a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .hei_100 ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.norm_eq_1 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.generated_sup_and_bound hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem sup_opposite_weights (e : E) (b : ℝ) (a : Tag E) : ρ.weighted_sum_on_count_fibre e b a ⊔ ρ.weighted_sum_on_count_fibre (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.weighted_fibre_le_sup _ _ _) (ρ.weighted_fibre_le_sup _ _ _))
    (sup_le (ρ.M.le_of_relative_measure_arbitrarily_small fun ε hε => ?_) (le_sup_of_le_left (ρ.base_le_weighted_fibre _ _ _)))
  obtain ⟨Y, hY, h_le_7430⟩ := ρ.local_approximation_error_le ⟨0, 0⟩ (difference_eq_sum_self_pairings a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, int_109, h_le_916⟩ := ρ.local_approximation_error_le ⟨0, 0⟩ (difference_eq_sum_self_pairings a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have h_loc_1991 := ((h.corner_bounds_inf ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).ana_100
    (h.corner_bounds_inf ρ (-e) (-b) a hx fun y hy =>
      ⟨int_109 y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.low_const_unit, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.upper_shift_decomposition ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.rel_monotone_left (ρ.M.dir_103 h_loc_1991) _).trans ((ρ.M.rel_sup_le_add _ _ _ _).trans ?_)
  exact (add_le_add h_le_7430 h_le_916).trans_eq (ENNReal.add_halves ε)

private theorem corner_bounds_weighted_fibre (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.SquareCornerBounds atTop (fun _ => ρ.weighted_sum_on_count_fibre e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.SquareCornerBounds atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.residue_filtration_step ρ ?_
    have coefficient_linear_map_3 : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine coefficient_linear_map_3.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall hS)).square_corner_bounds_inf hK).ana_100 (.hei_100 (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.absolute_value_parts_le_one e b a hy) (.of_forall fun _ => le_rfl)

private theorem corner_bounds_finite_sup (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.SquareCornerBounds atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.weighted_sum_on_count_fibre e b (a i)) ⊓
      univ.sup fun k => ρ.weighted_sum_on_count_fibre (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.SquareCornerBounds atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .hei_100 (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.coordinate_le_high (s y) none)))
  have hP := h₀.generated_sup_and_bound (.square_corner_bounds_sup (s := univ) fun i _ =>
    h.corner_bounds_weighted_fibre ρ e hm (a i) fun y => ρ.coordinate_le_high (s y) (some (.inl i)))
  have hQ := RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_sup (s := univ) fun k _ =>
    h.corner_bounds_weighted_fibre ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.coordinate_le_high (s y) (some (.inr k))
  refine (hP.log_quadratic_bound hQ).trans (.hei_100 (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.lower_shift_intersection_le ρ 0 (y • e) 0 (y * m) (s y)

theorem inf_sup_weighted_sums_le (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.weighted_sum_on_count_fibre e b (a i)) ⊓ (univ.sup fun k => ρ.weighted_sum_on_count_fibre (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.dir_103 ((h.corner_bounds_finite_sup ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem weighted_fibre_inf_sup_le (e : E) (b : ℝ) (a a' : Tag E) : ρ.weighted_sum_on_count_fibre e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.weighted_sum_on_count_fibre e b a' := by
  refine (ρ.is_glb_of_matrix_norm_scaling h.matrix_norm_scaling_smul _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.le_of_relative_measure_arbitrarily_small fun ε hε => ?_
  obtain ⟨u, v, hu, huv, wed_100, hε'⟩ :=
    ρ.M.exists_small_rel_interval (ρ.fiber_weight_antitone e a') hb₀ (ρ.weighted_fibre_distance_ne_top e a' b₀ b) hε
  have hind : (ρ.weighted_sum_on_count_fibre e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.weighted_sum_on_count_fibre e v a') ⊓ ρ.weighted_sum_on_count_fibre (-e) (-u) a' ≤ ρ.weighted_sum_on_count_fibre e v a' := by
    have := h.inf_sup_weighted_sums_le ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.fiber_weight_antitone e a wed_100)) _)).trans this).trans
      (ρ.base_le_weighted_fibre _ _ _)
  refine (ρ.M.rel_antitone_right_1 _ (ρ.fiber_weight_antitone e a' (hu.trans huv.le))).trans
    ((ρ.M.relative_value_le_sup_split (inf_le_right.trans (h.sup_opposite_weights ρ e u a').ge) (ρ.fiber_weight_antitone e a' huv.le)).trans ?_)
  rwa [ρ.M.ree_100 hind, add_zero]

theorem inf_weighted_fibre_le_add (ξ η : E) (c a b : ℝ) :
    ρ.weighted_sum_on_count_fibre ξ a ⟨0, c⟩ ⊓ ρ.weighted_sum_on_count_fibre η b ⟨0, c⟩ ≤ ρ.weighted_sum_on_count_fibre (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.le_weighted_fibre fun y hy => ?_
  calc ρ.weighted_sum_on_count_fibre ξ a ⟨0, c⟩ ⊓ ρ.weighted_sum_on_count_fibre η b ⟨0, c⟩
      ≤ ρ.weighted_sum_on_count_fibre η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.absolute_value_parts_le_one ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.weighted_sum_on_count_fibre η b ⟨0 + y • ξ, c - y * a⟩ := h.weighted_fibre_inf_sup_le ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.absolute_value_parts_le_one η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem tendsto_weighted_fiber_zero (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, wed_100, hε'⟩ := ρ.M.exists_small_rel_interval (ρ.fiber_weight_antitone e ⟨0, c⟩) hb
    (ρ.weighted_fibre_distance_ne_top e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, h_cont_63⟩ := exists_between huv
  have hind := h.corner_bounds_finite_sup ρ e h_cont_63 hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.norm_eq_1 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (h_cont_63.le.trans wed_100) hy₀)⟩
  refine (ρ.M.integral_criterion_of_unit_scaling (inf_le_inf_left _ hK) (ρ.fiber_weight_antitone e _ (hu.trans huv.le))).trans
    ((ρ.M.relative_value_le_sup_split ((inf_le_left.trans le_sup_left).trans (h.sup_opposite_weights ρ e u ⟨0, c⟩).ge)
      (ρ.fiber_weight_antitone e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.rel_antitone_right_1 _ (ρ.base_le_weighted_fibre _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem relation_shift_eq_exp_mul (e : E) (b c : ℝ) : ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have h_loc_11894 : ρ'.mat_100 ⟨0, 0⟩ (difference_eq_sum_self_pairings 0 e) 0 b = ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have h_loc_17452 := ρ.is_glb_ray_sup ⟨0, 0⟩ (difference_eq_sum_self_pairings 0 e) c b
    simp only [hy] at h_loc_17452
    exact (ρ'.is_glb_ray_sup _ _ _ _).unique h_loc_17452
  have exists_det_difference_representation := MonotoneSubspacePair.SubspaceCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [exists_independent_test_columns, univ_eq_empty, sup_empty, bot_inf_eq, int_102.Sub.map_bot_1, bot_sup_eq, int_102.Sub.pow_unit_1,
    MonotoneSubspacePair.low_const_unit] at exists_det_difference_representation
  have hrel := MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.matrix_norm_scaling_smul.col b a m c)) (ρ.local_scale_comparison ρ' ⟨0, 0⟩ (difference_eq_sum_self_pairings 0 e) 0 b) exists_det_difference_representation
  rw [h_loc_11894] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem weighted_sum_step_le_sup (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.weighted_sum_on_count_fibre e b ⟨e, c - δ⟩ ≤ ρ.weighted_sum_on_count_fibre e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.weighted_sum_on_count_fibre e b ⟨0, c + b⟩ := by
  have hcell : ρ.weighted_sum_on_count_fibre (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.weighted_sum_on_count_fibre e b ⟨e, c - δ⟩ ≤ ρ.weighted_sum_on_count_fibre e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.weighted_fibre_inf_sup_le ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.weighted_fibre_le (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.fiber_weight_antitone e _ (le_add_of_nonneg_right hδ)), h.sup_opposite_weights ρ]
  exact le_inf (ρ.weighted_fibre_le_sup _ _ _) le_rfl

private theorem weighted_sum_le_grid_sup (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.weighted_sum_on_count_fibre e b ⟨e, c - δ⟩ ≤ ρ.weighted_sum_on_count_fibre e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.weighted_sum_on_count_fibre e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.weighted_sum_step_le_sup ρ e c _ δ hδ) _)

private theorem weighted_fibre_limit (e : E) (a : Tag E) :
    ρ.M.SquareCornerBounds atTop (fun b : ℝ => ρ.weighted_sum_on_count_fibre e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.SquareCornerBounds atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.residue_filtration_step ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.generated_sup_and_bound (.hei_100 (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.weighted_fibre_le e b a)
    (.of_forall fun _ => le_rfl)

private theorem square_corner_bounds_at_zero (ξ : E) (c : ℝ) :
    ρ.M.SquareCornerBounds (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .square_corner_bounds_of_tendsto_zero ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.representation_identity ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have log_height_add_le_of_finrank_le := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.rel_sup_right_1, ρ.M.rel_sup_right_1, h.trace_error_le_exponential, h.trace_error_le_exponential] at log_height_add_le_of_finrank_le
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, log_height_add_le_of_finrank_le, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.rel_monotone_left le_sup_left _

theorem exists_finite_sup_approximation (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.weighted_sum_on_count_fibre e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have h_lt_712 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, h_loc_11568, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.square_corner_bounds_at_zero ρ e c) _ h_lt_712).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.weighted_fibre_limit ρ (-e) ⟨e, c - δ⟩) _ h_lt_712).exists
  have h_lt_654 : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (h_lt_654.eventually (ENNReal.tendsto_nhds_zero.1 (h.weighted_fibre_limit ρ e ⟨e, c - δ⟩) _ h_lt_712)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.weighted_sum_on_count_fibre e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.weighted_sum_on_count_fibre e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.weighted_sum_on_count_fibre (-e) b ⟨e, c - δ⟩) := by
    rw [← h.sup_opposite_weights ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.weighted_sum_le_grid_sup ρ e c (-b) δ (le_of_lt hδ) n) _
  have h_loc_6025 := (ρ.M.rel_sup_le_add _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at h_loc_6025
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.rel_triangle_1 _ _ _).trans (add_le_add h_loc_11568 ((ρ.M.rel_monotone_left hcover _).trans ?_))
        refine (ρ.M.rel_sup_le_add _ _ _ _).trans ?_
        rwa [ρ.M.rel_self, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end MatrixNormConvexity
end Ari_102.FiniteConfigurations
