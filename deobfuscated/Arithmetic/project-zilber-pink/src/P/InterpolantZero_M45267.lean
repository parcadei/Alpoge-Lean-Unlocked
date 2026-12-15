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

theorem step_le_of_vanishing_error {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, Con_101.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => Con_101.le_of_rel_nonpos ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := Mri_100.rel_map_le_of_subgroup_bound (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [Con_101.rel_triangle_1 A ((x n).step a) (x₀.step c)]

theorem tendsto_frobenius_scaling {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (filtration_eq_self_of_bounded R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : filtration_eq_self_of_bounded R z = z.prime_weight_bound_of_uniform_estimate R := Mri_100.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [filtration_eq_self_of_bounded, Mri_100.rounded_filtration_step, Mri_100.truncated_filtration_step, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using Mri_100.tendsto_dist_approx_zero z

theorem tendsto_projection_complement_zero (G : SquareSummableGrading M) :
    Tendsto (fun R : ℕ => Fin_101.exi_111 (1 - G.thi_100 (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.thi_100 (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.ext_of_mul_proj_eq fun l => by simp only [G.projection_sum_mul_projection, sum_projections_mul_projection_1, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.tendsto_projection_remainder.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem relative_measure_le_complement {u e : M.toint_102.admissible_endomorphisms} {P B : M.Sub Unit}
    (h : ∀ v ∈ bounded_aeval_of_common_denominator P, e.1 v = v → u.1 v ∈ bounded_aeval_of_common_denominator B) :
    Con_101.rel (P.transform_submodule u : M.Sub Unit) B ≤ Fin_101.exi_111 (1 - e) := by
  have h₁ := ratio_multiplier_add_sub u (inf_le_left (b := int_102.Sub.transform_submodule_2 (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (mem_iff_eval_unit_mem.2 (h _ (mem_iff_eval_unit_mem.1 hxP) h0.symm))
  have h₃ : eta_100 (P.transform_submodule (1 - e) : M.Sub Unit) ≤ Fin_101.exi_111 (1 - e) :=
    ratio_multiplier_mono (int_102.Sub.transform_submodule_mono _ le_top)
  linarith [submodule_measure_eq_image_add_kernel (1 - e) P, bottom_weight_eq_zero (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

@[simp] theorem interpolant_zero (a b c : M.F) : theta_triple_profile a b c ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = a := by
  simp [theta_triple_profile]
@[simp] theorem interpolant_one (a b c : M.F) : theta_triple_profile a b c ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = b := by
  simp [theta_triple_profile]
@[simp] theorem interpolant_infty (a b c : M.F) : theta_triple_profile a b c OnePoint.infty = c := by
  simp [theta_triple_profile]

theorem eq_zero_or_one_or_infty {v : OnePoint (padic_matrix_set_transform p)} :
    v ∈ projective_residue_finset p ↔ v = (0 : padic_matrix_set_transform p) ∨ v = (1 : padic_matrix_set_transform p) ∨ v = OnePoint.infty := by
  simp [projective_residue_finset]

theorem marked_fiber_sum_eq (f : OnePoint (padic_matrix_set_transform p) → ℝ) :
    ∑ v ∈ projective_residue_finset p, f v = f (0 : padic_matrix_set_transform p) + f (1 : padic_matrix_set_transform p) + f OnePoint.infty := by
  simp [projective_residue_finset, add_assoc]

theorem modified_theta_profile_eq_affine_value (T : ControlledDifferential M) (t : padic_matrix_set_transform p) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile T.x₀ T.x₁ T.x') t = T.valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1) := by
  refine finite_point_modification_eq_data p _ _ _ T.valuation_estimate_of_local_coordinates ![(0 : padic_matrix_set_transform p), OnePoint.infty, (1 : padic_matrix_set_transform p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [eq_zero_or_one_or_infty, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [Data_1.polynomial_expression_bound_map_of_monomials, ControlledDifferential.valuation_estimate_of_local_coordinates, ControlledDifferential.filtration_data_of_injective_cast, field_range_le_of_ratios_generate]
  · fin_cases v <;> simp [ControlledDifferential.valuation_estimate_of_local_coordinates]

theorem modified_theta_profile_dist_bound (a b c a' b' c' : M.F) (s : OnePoint (padic_matrix_set_transform p)) :
    dist (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s) (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (dist_finite_modification_le p _ _ _ s).trans_eq (by simp [marked_fiber_sum_eq])

theorem projective_residue_modification {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (padic_matrix_set_transform p)) (r : ℝ) :
    (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s).step r ≤
      (finite_point_modification p (projective_residue_finset p) (theta_triple_profile a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (padic_matrix_set_transform p) → ℝ := fun v =>
    if v = (0 : padic_matrix_set_transform p) then α else if v = (1 : padic_matrix_set_transform p) then β else γ
  rw [show α + β + γ = ∑ v ∈ projective_residue_finset p, w v by simp [marked_fiber_sum_eq, w], ← Mri_100.shift_step,
    ← finite_modification_translate_sum]
  refine finite_point_step_mono _ _ _ _ _ (fun v wed_100 a => ?_) r
  rcases eq_zero_or_one_or_infty.1 wed_100 with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem theta_profile_prime_power_scaling (a b c : M.F) (e : ℕ) (t : padic_matrix_set_transform p) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) (t ^ p ^ e : padic_matrix_set_transform p) := by
  classical
  refine (finite_point_modification_congr _ _ _ (fun v => (p : ℝ≥0) ^ e • theta_triple_profile a b c v) _ fun v _ => ?_).trans ?_
  · unfold theta_triple_profile; split_ifs <;> rfl
  rw [show projective_residue_finset p = Finset.map (exists_intermediate_field_with_indep_generators p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [eq_zero_or_one_or_infty, exists_intermediate_field_with_indep_generators], ← PolynomialMeasure.frobenius_up_coe p e t, ← rectification_map]
  exact congrArg (finite_point_modification p _ _) (ThresholdIndexedPath.specialization_up _ e _).symm

variable (G : SquareSummableGrading M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem transported_profile_identity (t : padic_matrix_set_transform p) :
    Tendsto (fun R => (scaled_pair_sum G b R).valuation_estimate_of_local_coordinates.exi_107.exi_113 (t, 1)) atTop
      (𝓝 (finite_point_modification p (projective_residue_finset p) (theta_triple_profile (arithmetic_function_family_of_intertwining G) b (polynomial_model_element G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendsto_frobenius_scaling (z := arithmetic_function_family_of_intertwining G) fun a => by simp [transport_step_eq_ceil]).add
      (tendsto_frobenius_scaling int)).add
      (tendsto_frobenius_scaling (z := polynomial_model_element G) fun a => by simp [model_step_eq_reflected_ceil]))
  rw [← modified_theta_profile_eq_affine_value]
  exact modified_theta_profile_dist_bound ..

theorem finite_modification_of_step_bounds
    (low : ∀ n, compatible_subobject_action (fun l : ℤ => b.step l) n (G.fif_100 (integer_indexed_coefficients (padic_matrix_set_transform p) (-1) (-1) n))) {t : padic_matrix_set_transform p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toint_102.admissible_endomorphismsˣ} (hu : u.1 = G.fif_100 fun H => t⁻¹ ^ H) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile (arithmetic_function_family_of_intertwining G) b (polynomial_model_element G)) t = exists_generic_factorization u b := by
  refine (Mri_100.eq_of_step_and_mass_bounds (fun a => ?_) ?_).symm
  · rw [step_transform, int a]
    refine (step_le_of_vanishing_error (transported_profile_identity G int t) (tendsto_projection_complement_zero G) ?_).trans
      ((finite_point_modification ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine relative_measure_le_complement fun v wed_100 hpr => ?_
    rw [hu]
    exact step_mem_of_compatible_action G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) wed_100 h₀ h₁
  · simp only [projection_finite_modification, marked_fiber_sum_eq, interpolant_zero, interpolant_one, interpolant_infty]
    unfold exists_generic_factorization Fin_101.map_mem_cone_of_maps_generators
    rw [Mri_100.map_filtration_value]
    linarith [polynomial_model_add_eq_zero G]

end Ari_102.Pri_101.PolynomialCongruences
