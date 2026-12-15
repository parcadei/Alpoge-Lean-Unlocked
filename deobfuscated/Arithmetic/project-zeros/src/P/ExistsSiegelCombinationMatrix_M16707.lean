module

public import P.AuxiliaryFunctionPairEq_M68708
import P.AnalyticLocalSection_M31330
import P.ExtensionValueEqExpMul_M13889

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def regular_function_pairing (r : FinitelyGeneratedRelAlgClosedBase C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : FinitelyGeneratedRelAlgClosedBase (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    MatrixNormConvexity r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure ColumnDecayBound (r : FinitelyGeneratedRelAlgClosedBase C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.regular_function_pair_condition u c₀
  kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : norm_scale σ b ≤ r.tendsto_of_flat_valuation_transfer ⟨pr 0, 0⟩ ⟨u, 0⟩

structure RowDecayBound (r : FinitelyGeneratedRelAlgClosedBase C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.regular_parameter_condition τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - norm_scale σ b ≤ r.tendsto_of_flat_valuation_transfer ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace regular_function_pairing
variable {r : FinitelyGeneratedRelAlgClosedBase C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : regular_function_pairing r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : MonotoneSubspacePair r)
include h hc hr

private theorem exists_siegel_combination_matrix : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : FinitelyGeneratedRelAlgClosedBase _ _),
    FilteredMatrixGauge_1.AnalyticLocalSection r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem gauge_eq_exp_sq_dist (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_siegel_combination_matrix h hc hr
  rw [← hr j, hC.gauge_eq_exp_sq_dist j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem relative_measure_eq_exp_mul_scale (j : J) (c b : ℝ) : ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * norm_scale √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_siegel_combination_matrix h hc hr
  rw [hC.relative_measure_eq_exp_mul_scale, hs]

theorem local_measure_eq_factor (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.mat_100 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (local_factor p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := exists_siegel_combination_matrix h hc hr
  exact hC.local_measure_eq_factor ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem auxiliary_function_pair_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      complex_auxiliary_function_2 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_siegel_combination_matrix h hc hr
  rw [hC.auxiliary_function_pair_eq j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem auxiliary_function_diagonal (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      complex_auxiliary_function_2 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := exists_siegel_combination_matrix h hc hr
  rw [hC.auxiliary_function_diagonal j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem valuation_projection_eq_exp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := exists_siegel_combination_matrix h hc hr
  rw [← hc j, hC.gauge_eq_exp_sq_dist j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem local_measure_sup_le (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.mat_100 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_siegel_combination_matrix h hc hr
  exact hC.local_measure_sup_le ρ j hy c hε

omit h hc hr in
private theorem kernel_le_local_mean (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b :=
  (MonotoneSubspacePair.is_glb_ray_sup ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem upper_le_local_bound (hs : r.MatrixNormScaling) (j : J) {b : ℝ} {u : C} (below : r.regular_function_pair_condition u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := exists_siegel_combination_matrix h hc hr
  refine (MonotoneSubspacePair.is_glb_of_matrix_norm_scaling ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', h_loc_13971, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between h_loc_13971
  have hK : ρ.M.SquareCornerBounds atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    FilteredMatrixGauge_1.square_corner_bounds_of_exp_decay ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [FilteredMatrixGauge_1.extension_value_eq_exp_mul hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (MonotoneSubspacePair.regular_upper_le_sup ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [MonotoneSubspacePair.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact CompleteStrictRank.dir_103 ρ.M (l := atTop) <|
    ((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall hU)).square_corner_bounds_inf hK).trans <|
      (RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall fun _ => FilteredMatrixGauge_1.sup_inf_interchange_le)).trans
        (hC.square_corner_bounds_of_lt ρ j c h1)

theorem sup_kernel_eq_local_mean (hs : r.MatrixNormScaling) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ColumnDecayBound r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (upper_le_local_bound h hc hr ρ hs j hu.below hu.kill c) (kernel_le_local_mean ρ j c b)
  refine le_antisymm hX (CompleteStrictRank.strict _ ?_)
  have hei_109 : ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (relative_measure_eq_exp_mul_scale h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.integral_criterion_of_unit_scaling le_sup_left le_rfl))
    rw [MonotoneSubspacePair.eval_relations_eq_zero_iff, FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at hei_109
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.integral_criterion_of_unit_scaling hX le_rfl).trans (relative_measure_eq_exp_mul_scale h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem local_bound_le_inf (hs : r.MatrixNormScaling) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.regular_parameter_condition τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (MonotoneSubspacePair.is_glb_ray_sup ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.SquareCornerBounds atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    FilteredMatrixGauge_1.square_corner_bounds_of_exp_decay ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.SquareCornerBounds atTop (fun _ : ℝ => ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall fun _ => le_rfl)).square_corner_bounds_inf hK).ana_100
    (RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (MonotoneSubspacePair.is_glb_ray_sup ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have trace_bound_of_entry_bounds : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (MonotoneSubspacePair.inf_high_le_regular_kernel ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [MonotoneSubspacePair.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact CompleteStrictRank.dir_103 ρ.M (l := atTop) <|
    ((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall fun _ => h0)).square_corner_bounds_inf hX).trans
      (RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (Eventually.of_forall fun y => FilteredMatrixGauge_1.inf_sup_le_of_inf_le (trace_bound_of_entry_bounds y)))

private theorem square_corner_bounds_right (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * norm_scale √(G j j) b)) :
    ρ.M.SquareCornerBounds (𝓝[>] b) (fun _ => Y) fun b' => ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * norm_scale √(G j j) b - Real.exp c * norm_scale √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * norm_scale √(G j j) b)).sub
      ((FilteredMatrixGauge_1.norm_scale_right_continuous (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact FilteredMatrixGauge_1.relative_measure_le_sub ρ.M.toRelativeSubmoduleMeasure (kernel_le_local_mean ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (FilteredMatrixGauge_1.norm_scale_nonneg _ _)) (relative_measure_eq_exp_mul_scale h hc hr ρ j c b')

theorem inf_sup_eq_local_bound (hs : r.MatrixNormScaling) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : RowDecayBound r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => local_bound_le_inf hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => MonotoneSubspacePair.local_mean_square_mono ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have trace_bound_of_entry_bounds : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [MonotoneSubspacePair.high.eq_1] using
      MonotoneSubspacePair.inf_high_le_regular_kernel ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := FilteredMatrixGauge_1.relative_dimension_decomposition ρ.M.toRelativeSubmoduleMeasure trace_bound_of_entry_bounds
  have h1 : r.tendsto_of_flat_valuation_transfer ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using gauge_eq_exp_sq_dist h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - norm_scale √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [MonotoneSubspacePair.eval_relations_eq_zero_iff, FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [MonotoneSubspacePair.eval_relations_eq_zero_iff, h1] at e
  refine le_antisymm (CompleteStrictRank.dir_103 ρ.M ((square_corner_bounds_right h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (CompleteStrictRank.dir_103 ρ.M
    ((square_corner_bounds_right h hc hr ρ j hj hcb (relative_measure_eq_exp_mul_scale h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((RelativeSubmoduleMeasure.relative_value_le_sup_split ρ.M.toRelativeSubmoduleMeasure (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [RelativeSubmoduleMeasure.rel_self, zero_add]; exact RelativeSubmoduleMeasure.integral_criterion_of_unit_scaling _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end regular_function_pairing
end Ari_102.FiniteConfigurations
