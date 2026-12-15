module

public import P.AuxiliaryFunctionPairEq_M68708
public import P.SquareCornerBounds_M24769
import P.NonemptyMonotoneSubspacePair_M65924
import P.LowConstUnit_M34025
import P.HomCongruenceOfTraceNondegenerate_M62702

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.FilteredMatrixGauge_1

variable {C R J : Type}

def tag_order_map (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tag_order_map_apply (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : tag_order_map p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_const_unit [Preorder C] [Preorder R] {r : FilteredMatrixGauge C R} (ρ : MonotoneSubspacePair r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [MonotoneSubspacePair.low]

theorem local_mean_square_reparametrize {r : FinitelyGeneratedRelAlgClosedBase C R} (ρ : MonotoneSubspacePair r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (tag_order_map pc) (tag_order_map pr)).mat_100 ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.mat_100 ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have dedekind_norm_condition_of_witt_hypotheses : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have analytic_matrix_criterion_1 := ρ.is_glb_ray_sup ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [dedekind_norm_condition_of_witt_hypotheses] at analytic_matrix_criterion_1
  exact (MonotoneSubspacePair.is_glb_ray_sup _ _ _ _ _).unique analytic_matrix_criterion_1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rescaled_coordinate (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure AnalyticLocalSection (r : FinitelyGeneratedRelAlgClosedBase C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : FinitelyGeneratedRelAlgClosedBase E E) (ξ : J → E) :
    Prop where
  norm_convexity : MatrixNormConvexity r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (tag_order_map pr ∘ b) (tag_order_map pc ∘ a) m =
      r'.N (tag_order_map (rescaled_coordinate ξ) ∘ b) (tag_order_map (rescaled_coordinate ξ) ∘ a) m

variable {r : FinitelyGeneratedRelAlgClosedBase C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : FinitelyGeneratedRelAlgClosedBase E E} {ξ : J → E}

def SamePowerClasses (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  MonotoneSubspacePair.SubspaceCorrespondence (ρ.pull (tag_order_map pc) (tag_order_map pr)) (ρ'.pull (tag_order_map (rescaled_coordinate ξ)) (tag_order_map (rescaled_coordinate ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace AnalyticLocalSection
variable (h : AnalyticLocalSection r pc pr c₀ r₀ r' ξ)
include h

theorem gauge_eq_exp_sq_dist (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.norm_convexity.gauge_eq_exp_sq_dist _ _ c d)

theorem auxiliary_function_pair_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      complex_auxiliary_function_2 ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag_order_map _), tag_order_map_apply, rescaled_coordinate, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.norm_convexity.auxiliary_function_pair_eq _ β β')

theorem auxiliary_function_diagonal (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      complex_auxiliary_function_2 ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tag_order_map _), tag_order_map_apply, rescaled_coordinate, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.norm_convexity.auxiliary_function_diagonal _ β β')

variable (j₀ : J) (ρ : MonotoneSubspacePair r) (ρ' : MonotoneSubspacePair r')

theorem subspace_comparison_of_norm_scaling {j₀ : J} {ρ : MonotoneSubspacePair r} {ρ' : MonotoneSubspacePair r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : SamePowerClasses pc pr ξ j₀ ρ ρ' A A') (hB : SamePowerClasses pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := MonotoneSubspacePair.SubspaceCorrespondence.subspace_comparison_of_norm_scaling (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem rescaled_filtration_comparison {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    SamePowerClasses pc pr ξ j₀ ρ ρ' (ρ.high (tag_order_map pc ∘ a) ⊓ ρ.low (tag_order_map pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tag_order_map (rescaled_coordinate ξ) ∘ a) ⊓ ρ'.low (tag_order_map (rescaled_coordinate ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := FiniteNormBounds.high_low_filtration_comparison (ρ.pull (tag_order_map pc) (tag_order_map pr)) (ρ'.pull (tag_order_map (rescaled_coordinate ξ)) (tag_order_map (rescaled_coordinate ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_const_unit, low_const_unit] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem same_power_classes_at_origin : SamePowerClasses pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [MonotoneSubspacePair.high] using h.rescaled_filtration_comparison j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem same_power_classes_join (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    SamePowerClasses pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [MonotoneSubspacePair.high, MonotoneSubspacePair.low, tag_order_map_apply, rescaled_coordinate] using
    h.rescaled_filtration_comparison j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem same_power_classes_meet_join (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    SamePowerClasses pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [MonotoneSubspacePair.high, MonotoneSubspacePair.low, tag_order_map_apply, rescaled_coordinate, h.hc] using
    h.rescaled_filtration_comparison j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem matching_power_classes (j : J) (c b : ℝ) :
    SamePowerClasses pc pr ξ j₀ ρ ρ' (ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b) (ρ'.weighted_sum_on_count_fibre (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (tag_order_map pc) (tag_order_map pr)).local_scale_comparison (ρ'.pull (tag_order_map (rescaled_coordinate ξ)) (tag_order_map (rescaled_coordinate ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : rescaled_coordinate ξ j = difference_eq_sum_self_pairings 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [local_mean_square_reparametrize, local_mean_square_reparametrize, h.hr, e, rescaled_coordinate, zero_smul] at cut

theorem same_power_classes_sup {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, SamePowerClasses pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    SamePowerClasses pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.same_power_classes_at_origin j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact MonotoneSubspacePair.SubspaceCorrespondence.sup (hA b) ih

theorem relative_measure_eq_exp_mul_scale (j : J) (c b : ℝ) : ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * norm_scale ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_monotone_subspace_pair
  rw [h.subspace_comparison_of_norm_scaling (h.matching_power_classes j ρ ρ' j c b) (h.same_power_classes_at_origin j ρ ρ'), h.norm_convexity.relation_shift_eq_exp_mul, h.norm_convexity.count_fiber_eq_norm_scale,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem local_measure_eq_factor (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.mat_100 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (local_factor p q s a b) := by
  obtain ⟨ρ'⟩ := r'.nonempty_monotone_subspace_pair
  exact (h.subspace_comparison_of_norm_scaling (MonotoneSubspacePair.SubspaceCorrespondence.inf (h.matching_power_classes j ρ ρ' j 0 a) (h.matching_power_classes j ρ ρ' j' 0 b)) (h.same_power_classes_at_origin j ρ ρ')).trans
    (h.norm_convexity.count_fiber_eq_local_factor ρ' _ _ hp hq hs a b)

theorem local_measure_sup_le (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.mat_100 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.nonempty_monotone_subspace_pair
  obtain ⟨B, hB⟩ := h.norm_convexity.exists_finite_sup_approximation ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_monotone_left (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.subspace_comparison_of_norm_scaling (h.same_power_classes_join j ρ ρ' j hy.le c) (h.same_power_classes_sup j ρ ρ' _ fun b => h.matching_power_classes j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (IntegrableFunctions_3.relative_join_le_add _ _ _).trans ?_
  rw [ρ'.M.ree_100 le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← IntegrableFunctions_3.fiber_sum_scaling ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem square_corner_bounds_of_lt (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.SquareCornerBounds atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.nonempty_monotone_subspace_pair
  have mab_100 := RelativeSubmoduleMeasure.SquareCornerBounds.generated_sup_and_bound (h.norm_convexity.tendsto_weighted_fiber_zero ρ' (ξ j) c hb)
    (.hei_100 (.of_forall fun _ => IntegrableFunctions_3.kernel_le_weighted_sum ρ' (ξ j) b ⟨0, c⟩))
  refine mab_100.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.subspace_comparison_of_norm_scaling (h.same_power_classes_meet_join j ρ ρ' j hy c _) (h.matching_power_classes j ρ ρ' j c b)).symm

end AnalyticLocalSection
end Ari_102.FiniteConfigurations.FilteredMatrixGauge_1
