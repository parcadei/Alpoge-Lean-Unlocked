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
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : FinitelyGeneratedRelAlgClosedBase (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    MatrixNormConvexity r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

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
    FilteredMatrixGauge_1.AnalyticLocalSection r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', norm_convexity, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨norm_convexity, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem gauge_eq_exp_sq_dist (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -, sq, -⟩ := exists_siegel_combination_matrix h hc hr
  rw [← hr j, exists_chart_for_parameter_fiber.gauge_eq_exp_sq_dist j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem relative_measure_eq_exp_mul_scale (j : J) (c b : ℝ) : ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * norm_scale √(G j j) b) := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -, -, norm⟩ := exists_siegel_combination_matrix h hc hr
  rw [exists_chart_for_parameter_fiber.relative_measure_eq_exp_mul_scale, norm]

theorem local_measure_eq_factor (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.mat_100 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.mat_100 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (local_factor p q s a b) := by
  obtain ⟨_, ξ, r', exists_chart_for_parameter_fiber, gram, sq, -⟩ := exists_siegel_combination_matrix h hc hr
  exact exists_chart_for_parameter_fiber.local_measure_eq_factor ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem auxiliary_function_pair_eq (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      complex_auxiliary_function_2 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -, -, norm⟩ := exists_siegel_combination_matrix h hc hr
  rw [exists_chart_for_parameter_fiber.auxiliary_function_pair_eq j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem auxiliary_function_diagonal (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.filtered_matrix_bound (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      complex_auxiliary_function_2 (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -, -, norm⟩ := exists_siegel_combination_matrix h hc hr
  rw [exists_chart_for_parameter_fiber.auxiliary_function_diagonal j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem valuation_projection_eq_exp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.tendsto_of_flat_valuation_transfer ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -, sq, -⟩ := exists_siegel_combination_matrix h hc hr
  rw [← hc j, exists_chart_for_parameter_fiber.gauge_eq_exp_sq_dist j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem local_measure_sup_le (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.mat_100 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -⟩ := exists_siegel_combination_matrix h hc hr
  exact exists_chart_for_parameter_fiber.local_measure_sup_le ρ j hy c hε

omit h hc hr in
private theorem kernel_le_local_mean (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.is_glb_ray_sup _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem upper_le_local_bound (hs : r.MatrixNormScaling) (j : J) {b : ℝ} {u : C} (below : r.regular_function_pair_condition u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', exists_chart_for_parameter_fiber, -⟩ := exists_siegel_combination_matrix h hc hr
  refine (ρ.is_glb_of_matrix_norm_scaling hs _ _ _ _).2 ?_
  rintro _ ⟨b'', h_loc_13971, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between h_loc_13971
  have weighted_coordinate_set : ρ.M.SquareCornerBounds atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine FilteredMatrixGauge_1.square_corner_bounds_of_exp_decay ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [MonotoneSubspacePair.low, univ_fin2] using ρ.regular_upper_le_sup below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.dir_103 (((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall plain)).square_corner_bounds_inf weighted_coordinate_set).trans
    ((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall fun _ => FilteredMatrixGauge_1.sup_inf_interchange_le)).trans (exists_chart_for_parameter_fiber.square_corner_bounds_of_lt ρ j c hb)))

theorem sup_kernel_eq_local_mean (hs : r.MatrixNormScaling) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : ColumnDecayBound r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (upper_le_local_bound h hc hr ρ hs j hu.below hu.kill c) (kernel_le_local_mean ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.tendsto_of_flat_valuation_transfer ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_sup_right_1, ρ.eval_relations_eq_zero_iff, FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, sub_zero, hr]
  have com_108 := FilteredMatrixGauge_1.relative_measure_le_sub ρ.M.toRelativeSubmoduleMeasure le_sup_right le (relative_measure_eq_exp_mul_scale h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (FilteredMatrixGauge_1.tag_valuation_nonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at com_108
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 com_108))

omit h hr in
private theorem local_bound_le_inf (hs : r.MatrixNormScaling) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.regular_parameter_condition τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.tendsto_of_flat_valuation_transfer ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have exists_marked_curve_family : ∀ y ≥ (0 : ℝ), ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.is_glb_ray_sup _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using exists_marked_curve_family 0 le_rfl
  have weighted_coordinate_set : ρ.M.SquareCornerBounds atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine FilteredMatrixGauge_1.square_corner_bounds_of_exp_decay ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [MonotoneSubspacePair.high, univ_fin2] using ρ.inf_high_le_regular_kernel below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have mab_100 : ρ.M.SquareCornerBounds atTop (fun _ => ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 ((eventually_ge_atTop 0).mono exists_marked_curve_family)).trans
      (((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall fun _ => le_rfl)).square_corner_bounds_inf weighted_coordinate_set).ana_100 (.hei_100 (.of_forall fun _ => le_rfl)))
  exact ρ.M.dir_103 (((RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall fun _ => plain)).square_corner_bounds_inf mab_100).trans
    (.hei_100 (.of_forall fun y => FilteredMatrixGauge_1.inf_sup_le_of_inf_le (trace y))))

private theorem square_corner_bounds_right (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * norm_scale √(G j j) b)) :
    ρ.M.SquareCornerBounds (𝓝[>] b) (fun _ => Y) fun b' => ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((FilteredMatrixGauge_1.norm_scale_right_continuous (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * norm_scale √(G j j) b)
  refine .square_corner_bounds_of_tendsto_zero (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact FilteredMatrixGauge_1.relative_measure_le_sub ρ.M.toRelativeSubmoduleMeasure (kernel_le_local_mean ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (FilteredMatrixGauge_1.norm_scale_nonneg _ _)) (relative_measure_eq_exp_mul_scale h hc hr ρ j c b')

theorem inf_sup_eq_local_bound (hs : r.MatrixNormScaling) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : RowDecayBound r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.mat_100 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => local_bound_le_inf hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.local_mean_square_mono ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * norm_scale √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [MonotoneSubspacePair.high] using ρ.inf_high_le_regular_kernel hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.tendsto_of_flat_valuation_transfer ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using gauge_eq_exp_sq_dist h hc hr j le_rfl c 0
    have split := FilteredMatrixGauge_1.relative_dimension_decomposition ρ.M.toRelativeSubmoduleMeasure trace
    rw [ρ.eval_relations_eq_zero_iff, ρ.eval_relations_eq_zero_iff, plain, FilteredMatrixGauge_1.extension_value_eq_exp_mul hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_sup_right_1, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (FilteredMatrixGauge_1.tag_valuation_nonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.dir_103 ((square_corner_bounds_right h hc hr ρ j hj above len).trans (.hei_100 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.dir_103 ((square_corner_bounds_right h hc hr ρ j hj mono (relative_measure_eq_exp_mul_scale h hc hr ρ j c b).le).trans
      (.hei_100 (eventually_mem_nhdsWithin.mono above))))

end regular_function_pairing
end Ari_102.FiniteConfigurations
