module

public import P.ArithmeticFunctionFamilyOfIntertwining_M16723
public import P.WeightedIrreducibilityBounds_M30832
public import P.OnePointMapZero_M05655
import P.ExistsLimitPolynomialSystem_M65294
import P.SmulStepBounds_M47387
import P.InfStepLeSumStep_M77897

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace Ari_102.Pri_101.PolynomialCongruences
open weighted_atlas_transform Fin_101 MetricCone Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.MatrixSubmodules_1

section Limits
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem step_le_of_vanishing_error {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, Con_101.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => Con_101.le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (Con_101.rel_triangle_1 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (Mri_100.rel_map_le_of_subgroup_bound (x n) x₀ a hr)

theorem tendsto_frobenius_scaling {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (filtration_eq_self_of_bounded R z) z) atTop (𝓝 0) := by
  refine (Mri_100.tendsto_dist_approx_zero z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine Mri_100.ext (funext fun a => ?_)
  rw [(bounded_integral_filtration_of_element R z).1 a, truncate_step, Mri_100.truncated_filtration_step, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_projection_complement_zero (G : SquareSummableGrading M) :
    Tendsto (fun R : ℕ => Fin_101.exi_111 (1 - G.thi_100 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendsto_projection_remainder.comp lim).congr fun R => ?_
  refine congrArg (fun e => Fin_101.exi_111 (1 - e)) (G.ext_of_mul_proj_eq fun i => ?_)
  rw [sum_projections_mul_projection_1, G.projection_sum_mul_projection]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem relative_measure_le_complement {u e : M.toint_102.admissible_endomorphisms} {P B : M.Sub Unit} (h : ∀ v ∈ bounded_aeval_of_common_denominator P, e.1 v = v → u.1 v ∈ bounded_aeval_of_common_denominator B) :
    Con_101.rel (P.transform_submodule u : M.Sub Unit) B ≤ Fin_101.exi_111 (1 - e) := by
  have le : (P ⊓ int_102.Sub.transform_submodule_2 (1 - e) ⊥).transform_submodule u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (int_102.Sub.mem_bot_of_empty_variables.1 hx.2) ()
    exact complexity_bound_mono le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := ratio_multiplier_add_sub u inf_le_left le
  rw [bottom_weight_eq_zero, submodule_measure_eq_image_add_kernel (1 - e) P] at this
  linarith [ratio_multiplier_mono (transform_le_restriction (1 - e) P), neg_lt_multiplier_im (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

@[simp] theorem interpolant_zero (a b c : M.F) : theta_triple_profile a b c ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = a := by simp [theta_triple_profile]
@[simp] theorem interpolant_one (a b c : M.F) : theta_triple_profile a b c ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = b := by simp [theta_triple_profile]
@[simp] theorem interpolant_infty (a b c : M.F) : theta_triple_profile a b c OnePoint.infty = c := by simp [theta_triple_profile]

theorem eq_zero_or_one_or_infty {v : OnePoint (padic_matrix_set_transform p)} :
    v ∈ projective_residue_finset p ↔ v = (0 : padic_matrix_set_transform p) ∨ v = (1 : padic_matrix_set_transform p) ∨ v = OnePoint.infty := by simp [projective_residue_finset]

theorem marked_fiber_sum_eq (f : OnePoint (padic_matrix_set_transform p) → ℝ) :
    ∑ v ∈ projective_residue_finset p, f v = f (0 : padic_matrix_set_transform p) + f (1 : padic_matrix_set_transform p) + f OnePoint.infty := by
  classical
  rw [projective_residue_finset, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem modified_theta_profile_eq_affine_value (T : ControlledDifferential M) (t : padic_matrix_set_transform p) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile T.x₀ T.x₁ T.x') t = T.valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1) := by
  refine finite_point_modification_eq_data p _ _ _ T.valuation_estimate_of_local_coordinates ![(0 : padic_matrix_set_transform p), OnePoint.infty, (1 : padic_matrix_set_transform p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [eq_zero_or_one_or_infty]
    tauto
  · fin_cases v <;> simp [Data_1.polynomial_expression_bound_map_of_monomials, ControlledDifferential.valuation_estimate_of_local_coordinates, ControlledDifferential.filtration_data_of_injective_cast, field_range_le_of_ratios_generate]
  · fin_cases v <;> simp [ControlledDifferential.valuation_estimate_of_local_coordinates]

theorem modified_theta_profile_dist_bound (a b c a' b' c' : M.F) (s : OnePoint (padic_matrix_set_transform p)) :
    dist (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s) (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [marked_fiber_sum_eq] using dist_finite_modification_le p (projective_residue_finset p) (theta_triple_profile a b c) (theta_triple_profile a' b' c') s

theorem projective_residue_modification {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (padic_matrix_set_transform p)) (r : ℝ) :
    (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s).step r ≤ (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (padic_matrix_set_transform p) → ℝ := fun v => if v = (0 : padic_matrix_set_transform p) then α else if v = (1 : padic_matrix_set_transform p) then β else γ
  have sum : ∑ v ∈ projective_residue_finset p, k v = α + β + γ := by simp [marked_fiber_sum_eq, k]
  rw [← Mri_100.shift_step, ← sum, ← finite_modification_translate_sum]
  refine finite_point_step_mono p _ _ _ s (fun v wed_100 => ?_) r
  rcases eq_zero_or_one_or_infty.1 wed_100 with rfl | rfl | rfl <;> simpa [k]

theorem theta_profile_prime_power_scaling (a b c : M.F) (e : ℕ) (t : padic_matrix_set_transform p) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) (t ^ p ^ e : padic_matrix_set_transform p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (exists_intermediate_field_with_indep_generators p) = projective_residue_finset p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty, projective_residue_finset]
  have h := rectification_map p (theta_triple_profile a b c) ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (padic_matrix_set_transform p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [coordinate_derivative_of_simple_root, ThresholdIndexedPath.specialization_up, nodes, PolynomialMeasure.frobenius_up_coe] at h
  rw [← h]
  refine finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_
  rcases eq_zero_or_one_or_infty.1 wed_100 with rfl | rfl | rfl <;> simp

variable (G : SquareSummableGrading M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem transported_profile_identity (t : padic_matrix_set_transform p) :
    Tendsto (fun R => (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1)) atTop (𝓝 (finite_point_modification p (projective_residue_finset p) (theta_triple_profile (arithmetic_function_family_of_intertwining G) b (polynomial_model_element G)) t)) := by
  have lim := ((tendsto_frobenius_scaling (z := arithmetic_function_family_of_intertwining G) fun a => by rw [transport_step_eq_ceil, transport_step_eq_ceil, Int.ceil_intCast]).add
    (tendsto_frobenius_scaling int)).add (tendsto_frobenius_scaling (z := polynomial_model_element G) fun a => by rw [model_step_eq_reflected_ceil, model_step_eq_reflected_ceil, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← modified_theta_profile_eq_affine_value]
  exact modified_theta_profile_dist_bound ..

theorem finite_modification_of_step_bounds (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) n))) {t : padic_matrix_set_transform p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toint_102.admissible_endomorphismsˣ} (hu : u.1 = G.fif_100 fun H => t⁻¹ ^ H) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile (arithmetic_function_family_of_intertwining G) b (polynomial_model_element G)) t = exists_generic_factorization u b := by
  have abs_le_one_of_is_integral : ∀ l : ℤ, (b.step l).transform_submodule u.1 ≤ (finite_point_modification p (projective_residue_finset p) (theta_triple_profile (arithmetic_function_family_of_intertwining G) b (polynomial_model_element G)) t).step l := fun l => by
    refine step_le_of_vanishing_error (transported_profile_identity G int t) (tendsto_projection_complement_zero G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact relative_measure_le_complement fun v hb wed_100 => hu ▸ step_mem_of_compatible_action G low wed_100 hR hb h₀ h₁
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) (le_of_eq ?_)).symm
  · rw [step_transform, int]
    exact (abs_le_one_of_is_integral _).trans (Mri_100.anti _ (Int.le_ceil a))
  · rw [projection_finite_modification, marked_fiber_sum_eq, interpolant_zero, interpolant_one, interpolant_infty, add_right_comm, polynomial_model_add_eq_zero, zero_add]
    rw [exists_generic_factorization, Fin_101.map_mem_cone_of_maps_generators, Mri_100.map_filtration_value]

end Ari_102.Pri_101.PolynomialCongruences
