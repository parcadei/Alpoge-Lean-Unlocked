module

public import P.ArithmeticAction_M35644
public import P.ExistsUniformWittBound_M47425
public import P.ExistsMultipleOfEigenvalueMem_M54380
public import P.Bounded_M58991
import P.ExistsContinuousPolynomialDividedDiffe_M64608

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem Closed_1.exists_filtration_point (T : Closed_1) {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : paired_integrals_eq_diagonal 𝔏 = 1) (disjoint_average_norm_dist_bounds : 𝔏 →o T.toint_102.Sub Unit)
    (pure : ∀ S, T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)) (lift_value_eq : ∀ S, T.exi_111 (disjoint_average_norm_dist_bounds S) = val S) :
    ∃ filtration_point : Mri_100 𝔏 → T.toCommensurableSublatticeFamily.X, Continuous filtration_point ∧ ∀ y : Mri_100 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (disjoint_average_norm_dist_bounds (y.step β))) (filtration_point y).pt.1 :=
  Closed_1.LatticeSubobjectRepresentation.exists_filtration_point ⟨hm, disjoint_average_norm_dist_bounds, pure, lift_value_eq⟩

structure Place_1 (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : Closed_1
  pairing_singleton_eq_integral : paired_integrals_eq_diagonal 𝔏 = 1
  disjoint_average_norm_dist_bounds : 𝔏 →o T.toint_102.Sub Unit
  pure : ∀ S, T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)
  lift_value_eq : ∀ S, T.exi_111 (disjoint_average_norm_dist_bounds S) = val S
  B : Set T.toCommensurableSublatticeFamily.X
  clo_100 : NonemptyClosedConvexSet B
  filtration_point : Mri_100 𝔏 → T.toCommensurableSublatticeFamily.X
  point_mem_unit_carrier : ∀ y, filtration_point y ∈ B
  continuous_val_1 : Continuous filtration_point
  finite_range_condition : ∀ y : Mri_100 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.exists_uniform_valuation_bound_of_is_algebraic (-β) (disjoint_average_norm_dist_bounds (y.step β))) (filtration_point y).pt.1

namespace Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)
def compact_chart_density_gluing (n : v.T.toCommensurableSublatticeFamily.X) : ℝ := v.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1
def exists_fixed_tripotent_of_idempotent (y : Mri_100 𝔏) : v.T.toCommensurableSublatticeFamily.X := v.filtration_point y.exists_maximal_ideal_of_valuation
def b (y : Mri_100 𝔏) (n : v.T.toCommensurableSublatticeFamily.X) : ℝ := modular_matrix_entry (fun ξ : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (ξ • y)) n
def place_of_closed_set (T : Closed_1) (hm : paired_integrals_eq_diagonal 𝔏 = 1) (disjoint_average_norm_dist_bounds : 𝔏 →o T.toint_102.Sub Unit)
    (pure : ∀ S, T.PrincipalPartBasis (disjoint_average_norm_dist_bounds S)) (lift_value_eq : ∀ S, T.exi_111 (disjoint_average_norm_dist_bounds S) = val S) : Place_1 𝔏 where
  T := T
  pairing_singleton_eq_integral := hm
  disjoint_average_norm_dist_bounds := disjoint_average_norm_dist_bounds
  pure := pure
  lift_value_eq := lift_value_eq
  B := Set.univ
  clo_100 := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ProjectiveKobayashiChain.o, trivial⟩⟩
  filtration_point := (T.exists_filtration_point hm disjoint_average_norm_dist_bounds pure lift_value_eq).choose
  point_mem_unit_carrier _ := trivial
  continuous_val_1 := (T.exists_filtration_point hm disjoint_average_norm_dist_bounds pure lift_value_eq).choose_spec.1
  finite_range_condition := (T.exists_filtration_point hm disjoint_average_norm_dist_bounds pure lift_value_eq).choose_spec.2

open Closed_1.LatticeSubobjectRepresentation
private def pre : v.T.LatticeSubobjectRepresentation 𝔏 := ⟨v.pairing_singleton_eq_integral, v.disjoint_average_norm_dist_bounds, v.pure, v.lift_value_eq⟩
private theorem filtration_point_of_finite_range {y : Mri_100 𝔏} (hy : (Set.range y.step).Finite) : v.pre.curve_subobject_condition y.step (v.filtration_point y).pt.1 :=
  v.finite_range_condition y hy
private theorem eq_of_eq_on_finite_filtrations {Y : Type} [MetricSpace Y] {f g : Mri_100 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Mri_100 𝔏, (Set.range y.step).Finite → f y = g y) (y : Mri_100 𝔏) : f y = g y :=
  congrFun (hf.ext_on Mri_100.dense_finite_range_steps hg h) y

theorem image_top_eq_power : v.disjoint_average_norm_dist_bounds ⊤ = v.T.o := v.pre.image_top_eq_power
theorem local_image_bot : v.disjoint_average_norm_dist_bounds ⊥ = ⊥ := v.pre.local_image_bot
theorem filtration_point_lipschitz : LipschitzWith 1 v.filtration_point := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : Mri_100 𝔏 × Mri_100 𝔏 | dist (v.filtration_point p.1) (v.filtration_point p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.continuous_val_1.comp continuous_fst).dist (v.continuous_val_1.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (Mri_100.dense_finite_range_steps.prod Mri_100.dense_finite_range_steps (y, y'))
  exact (v.filtration_point_of_finite_range hp.1).dist_le_of_approx_minimizers (v.filtration_point_of_finite_range hp.2) (Mri_100.finite_left_step_of_finite_range hp.1) (Mri_100.finite_left_step_of_finite_range hp.2)
theorem filtration_point_value (y : Mri_100 𝔏) : v.compact_chart_density_gluing (v.filtration_point y) = y.mul_volume_ball_le_lintegral_of_circle_average :=
  eq_of_eq_on_finite_filtrations (ProjectiveKobayashiChain.continuous_chart_density.comp v.continuous_val_1) Mri_100.continuous_projection_action (fun _ hz =>
    ((v.filtration_point_of_finite_range hz).compact_chart_density_gluing (Mri_100.finite_left_step_of_finite_range hz)).trans (Mri_100.finite_left_step_of_finite_range hz).projection_coloring_eq.symm) y
theorem filtration_point_scalar_action (y : Mri_100 𝔏) (c : ℝ) : (v.filtration_point (y.represents_ultralimit_scalar_action c)).pt.1 = v.T.exists_uniform_valuation_bound_of_is_algebraic (-c) (v.filtration_point y).pt.1 := by
  have iso : Isometry (ProjectiveKobayashiChain.shift c : v.T.toCommensurableSublatticeFamily.X → _) := Isometry.of_dist_eq (ProjectiveKobayashiChain.dist_shift c)
  have e : v.filtration_point (y.represents_ultralimit_scalar_action c) = (v.filtration_point y).shift c := by
    refine eq_of_eq_on_finite_filtrations (v.continuous_val_1.comp (Mri_100.isometry_scalar_action c).continuous) (iso.continuous.comp v.continuous_val_1)
      (fun z hz => point_ext ?_) y
    exact ((v.filtration_point_of_finite_range (Mri_100.finite_range_scaled_steps hz c)).unique ((v.filtration_point_of_finite_range hz).exists_uniform_valuation_bound_of_is_algebraic (Mri_100.finite_left_step_of_finite_range hz) c)).trans
      (shift_val c _).symm
  rw [e, ProjectiveKobayashiChain.residue_weight_pair_of_open_set, shift_val]
theorem filtration_point_bound (y : Mri_100 𝔏) : (v.exists_fixed_tripotent_of_idempotent y).pt.1 = v.T.exists_uniform_valuation_bound_of_is_algebraic y.mul_volume_ball_le_lintegral_of_circle_average (v.filtration_point y).pt.1 := by
  rw [exists_fixed_tripotent_of_idempotent, Mri_100.exists_maximal_ideal_of_valuation, filtration_point_scalar_action, neg_neg]
private theorem filtration_point_zero : v.filtration_point 0 = ProjectiveKobayashiChain.o :=
  point_ext (((v.filtration_point_of_finite_range Mri_100.finite_valuation_ne_one).unique curve_condition_zero_filtration).trans base_point_val.symm)
theorem valuation_transform_zero : v.exists_fixed_tripotent_of_idempotent 0 = ProjectiveKobayashiChain.o := by rw [exists_fixed_tripotent_of_idempotent, Mri_100.valuation_zero_2, filtration_point_zero]
theorem coordinate_mem_first_power (y : Mri_100 𝔏) : v.exists_fixed_tripotent_of_idempotent y ∈ v.B := v.point_mem_unit_carrier _
theorem map_origin_eq_zero : v.compact_chart_density_gluing ProjectiveKobayashiChain.o = 0 := v.T.toCommensurableSublatticeFamily.map_origin_eq_zero Unit

private theorem filtration_point_distance_to_origin (y : Mri_100 𝔏) : dist (v.filtration_point y) ProjectiveKobayashiChain.o = isi_100 y :=
  eq_of_eq_on_finite_filtrations (v.continuous_val_1.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.filtration_point_of_finite_range hz).dist_origin_eq_integral (Mri_100.finite_left_step_of_finite_range hz)) y
private theorem filtration_ray_growth (y : Mri_100 𝔏) : curve_growth_condition_1 (fun ξ : ℝ≥0 => v.filtration_point (ξ • y)) (isi_100 y) := fun s t => by
  refine le_antisymm ((v.filtration_point_lipschitz.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, curve_growth_condition_smul y s t]
  · have := abs_dist_sub_le (v.filtration_point (s • y)) (v.filtration_point (t • y)) ProjectiveKobayashiChain.o
    rwa [filtration_point_distance_to_origin, filtration_point_distance_to_origin, gauss_valuation_smul, gauss_valuation_smul, ← sub_mul, abs_mul, abs_of_nonneg (matrix_norm_nonneg y),
      mul_comm] at this
private theorem action_equivariant_and_weight_invariant (ξ : ℝ≥0) (y : Mri_100 𝔏) : v.exists_fixed_tripotent_of_idempotent (ξ • y) = v.filtration_point (ξ • y.exists_maximal_ideal_of_valuation) := by rw [exists_fixed_tripotent_of_idempotent, Mri_100.filtration_value_smul]
private theorem filtration_smul_growth (y : Mri_100 𝔏) : curve_growth_condition_1 (fun ξ : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (ξ • y)) (isi_100 y.exists_maximal_ideal_of_valuation) := by
  simp only [action_equivariant_and_weight_invariant]
  exact v.filtration_ray_growth y.exists_maximal_ideal_of_valuation
private theorem filtration_point_zero_smul (y : Mri_100 𝔏) : v.exists_fixed_tripotent_of_idempotent ((0 : ℝ≥0) • y) = ProjectiveKobayashiChain.o := by rw [MetricCone.nnreal_zero_smul, valuation_transform_zero]

theorem coefficient_eq_step_integral (y : Mri_100 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.compact_chart_density_gluing n = 0) :
    v.b y n = ∫ β, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.exists_maximal_ideal_of_valuation.step).Finite := Mri_100.finite_range_scaled_steps hy _
  rw [b, matrix_entry_eq_integral (P := v.pre) hy' (fun ξ => ?_) (v.filtration_smul_growth y) (v.filtration_point_zero_smul y),
    ← integral_sub_right_eq_self (fun β => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds (y.step β)) n.pt.1) (-y.mul_volume_ball_le_lintegral_of_circle_average)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [filtration_subobject_value, show v.T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [action_equivariant_and_weight_invariant]
    exact v.filtration_point_of_finite_range (Mri_100.finite_range_step_smul hy' ξ)
theorem filtration_projection_properties (y y' : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent y') ≤ dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation ∧ v.compact_chart_density_gluing (v.exists_fixed_tripotent_of_idempotent y) = 0 ∧
    curve_growth_condition_1 (fun ξ : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (ξ • y)) (isi_100 y.exists_maximal_ideal_of_valuation) ∧ v.exists_fixed_tripotent_of_idempotent ((0 : ℝ≥0) • y) = ProjectiveKobayashiChain.o ∧
    ∀ n n', v.compact_chart_density_gluing n = 0 → v.compact_chart_density_gluing n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation * dist n n' := by
  refine ⟨by simpa [exists_fixed_tripotent_of_idempotent] using v.filtration_point_lipschitz.dist_le_mul y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation, by rw [exists_fixed_tripotent_of_idempotent, filtration_point_value, Mri_100.filtration_invariant_eq_zero v.pairing_singleton_eq_integral],
    v.filtration_smul_growth y, v.filtration_point_zero_smul y, fun n n' _ _ => ?_⟩
  refine (v.filtration_smul_growth y).matrix_entry_difference_lipschitz (v.filtration_smul_growth y') (fun t => ?_) n n'
  refine (v.filtration_point_lipschitz.dist_le_mul _ _).trans_eq ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_one, one_mul, mul_comm]
theorem base_value_eq_zero (y : Mri_100 𝔏) : v.b y ProjectiveKobayashiChain.o = 0 := by
  rw [← v.filtration_point_zero_smul y]
  exact two_point_test_value_zero fun ξ : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (ξ • y)
theorem bound_smul (ξ : ℝ≥0) (c : ℝ) (y : Mri_100 𝔏) (n) : v.b ((ξ • y).represents_ultralimit_scalar_action c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (t • (ξ • y).represents_ultralimit_scalar_action c)) = fun t : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent ((t * ξ) • y) := funext fun t => by
    rw [v.action_equivariant_and_weight_invariant t, v.action_equivariant_and_weight_invariant (t * ξ), Mri_100.scalar_action_preserves_valuation v.pairing_singleton_eq_integral, Mri_100.filtration_value_smul ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.filtration_smul_growth y).matrix_entry_reparametrize ξ n
theorem busemann_function_condition (y : Mri_100 𝔏) : real_function_measure_condition (v.b y) := fun n n' t ht => by
  simp only [b]
  exact two_point_test_measure_condition (v.filtration_smul_growth y) n n' t ht
theorem abs_coordinate_le_mul_dist (y : Mri_100 𝔏) (n) : |v.b y n| ≤ isi_100 y.exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o := by
  have := (v.filtration_smul_growth y).modular_entry_lipschitz_1 n ProjectiveKobayashiChain.o
  rwa [show modular_matrix_entry (fun ξ : ℝ≥0 => v.exists_fixed_tripotent_of_idempotent (ξ • y)) ProjectiveKobayashiChain.o = 0 from v.base_value_eq_zero y, sub_zero] at this
theorem dist_basepoint_eq_filtration_value (y : Mri_100 𝔏) : dist (v.exists_fixed_tripotent_of_idempotent y) ProjectiveKobayashiChain.o = isi_100 y.exists_maximal_ideal_of_valuation := v.filtration_point_distance_to_origin y.exists_maximal_ideal_of_valuation
theorem density_fiber_closed_convex : NonemptyClosedConvexSet {n ∈ v.B | v.compact_chart_density_gluing n = 0} :=
  v.clo_100.intertwining_of_right_inverse (ProjectiveKobayashiChain.density_fiber_closed_convex ⟨ProjectiveKobayashiChain.o, v.map_origin_eq_zero⟩) ⟨v.exists_fixed_tripotent_of_idempotent 0, v.coordinate_mem_first_power 0, v.valuation_transform_zero ▸ v.map_origin_eq_zero⟩
theorem pairing_le_and_dist_sq_le (y z : Mri_100 𝔏) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ v.b y (v.exists_fixed_tripotent_of_idempotent z) ∧ ∀ n, v.compact_chart_density_gluing n = 0 →
    dist n (v.exists_fixed_tripotent_of_idempotent y) ^ 2 ≤ dist n ProjectiveKobayashiChain.o ^ 2 + isi_100 y.exists_maximal_ideal_of_valuation ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← two_point_test_value_smul]
    refine le_of_tendsto_of_tendsto' ((curve_growth_condition_smul y.exists_maximal_ideal_of_valuation).tendsto_curve_distance z.exists_maximal_ideal_of_valuation) ((v.filtration_smul_growth y).tendsto_curve_distance (v.exists_fixed_tripotent_of_idempotent z))
      fun t => ?_
    have short : dist (v.exists_fixed_tripotent_of_idempotent z) (v.exists_fixed_tripotent_of_idempotent (t • y)) ≤ dist z.exists_maximal_ideal_of_valuation (t • y.exists_maximal_ideal_of_valuation) := Mri_100.filtration_value_smul t y ▸ (v.filtration_projection_properties z (t • y)).1
    rw [curve_distance, curve_distance, (curve_growth_condition_smul y.exists_maximal_ideal_of_valuation).dist_paired_coordinates, (v.filtration_smul_growth y).dist_paired_coordinates]
    gcongr
  · intro n _
    have := (v.filtration_smul_growth y).dist_sq_endpoint_le n
    rwa [one_smul, filtration_point_zero_smul] at this
theorem filtration_transport_of_isometry (g : v.T.toCommensurableSublatticeFamily.X → v.T.toCommensurableSublatticeFamily.X) (hg : Isometry g) (γ : Mri_100 𝔏 → Mri_100 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.exists_maximal_ideal_of_valuation = (γ y).exists_maximal_ideal_of_valuation)
    (h : ∀ y, (Set.range y.step).Finite → v.filtration_point (γ y) = g (v.filtration_point y)) (y : Mri_100 𝔏) (n) :
    v.exists_fixed_tripotent_of_idempotent (γ y) = g (v.exists_fixed_tripotent_of_idempotent y) ∧ v.b (γ y) (g n) = v.b y n := by
  have tripotent_independent_of_choice : ∀ z, v.exists_fixed_tripotent_of_idempotent (γ z) = g (v.exists_fixed_tripotent_of_idempotent z) := fun z => by
    rw [exists_fixed_tripotent_of_idempotent, ← hc]
    exact eq_of_eq_on_finite_filtrations (v.continuous_val_1.comp hγ) (hg.continuous.comp v.continuous_val_1) h z.exists_maximal_ideal_of_valuation
  refine ⟨tripotent_independent_of_choice y, ?_⟩
  simp only [b, ← hs, tripotent_independent_of_choice]
  exact matrix_entry_isometry hg _ n
end Place_1

end Ari_102
