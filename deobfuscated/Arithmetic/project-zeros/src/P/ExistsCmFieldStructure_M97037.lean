module

public import P.FlatConditionTranspose_M42797
public import P.TendstoMatrixFamilyEstimate_M30559

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixBounds

variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {j : ℕ}

theorem exists_cm_field_structure (I : Finset indexed_three_by_three_matrix) : ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), Nonempty (CMFieldProperties_1 I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => CMFieldProperties_1.nonempty_blowup_comparison)

theorem exists_nonzero_transfer [Nonempty (CMFieldProperties_1 I j)] (x : configuration_space indexed_three_by_three_matrix) : ∃ ω, (configuration_valuation_transfer I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (CMFieldProperties_1 I j)›
  exact ⟨ω, fun h => by
    simpa [configuration_valuation_transfer, configuration_transfer] using congrFun h fun t => Option.rec ω (fun e => CMFieldProperties_1.scaled_pair_sum (x e) ω) t⟩

theorem scaled_configuration_tendsto_zero (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a).inv_product_pos_and_le_inv_mul_pow) atTop (𝓝 0) := by
  simp_rw [Moc_101.cover_scale_mul _ ha]
  simpa using (valuation_cover_tendsto_zero I x).const_mul a

theorem scaled_expectation_tendsto_gaussian (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (wed_100 : GaussianMomentLimit F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (exi_114 s (Moc_101.finite_family_of_curried_bounds _) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (s * a))).ex F s) bounded_polynomial_field_transfer
      (𝓝 (Real.exp (a ^ 2 * configuration_weight_3 I x ^ 2 / 2))) := by
  refine (wed_100.one a ha).congr fun j => ?_
  have h := FiniteVariableFamily.ex_scale F (G := 1) hF (exi_114 1 (Moc_101.finite_family_of_curried_bounds _) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)) hs
  rw [← trace_bound_scale_eval, constant_family_scale, weighted_scale_mul_1, mul_one] at h; rw [h]
  exact le_antisymm (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (.exists_root_reflection_matrix _) (valuation_transfer_scale_equiv hx ha).1) one_pos)
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (.exists_root_reflection_matrix _) (valuation_transfer_scale_equiv hx ha).2) one_pos)

theorem tendsto_of_gaussian_moments (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (wed_100 : GaussianMomentLimit F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (exi_114 s (Moc_101.finite_family_of_curried_bounds _) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (s * a))).is_analytic_over_of_involution_preserving F) bounded_polynomial_field_transfer
      (𝓝 (s * (a ^ 2 * configuration_weight_3 I x ^ 2 / 2))) := by
  have h := scaled_expectation_tendsto_gaussian hF hx wed_100 hs ha
  rw [← Real.log_exp (a ^ 2 * configuration_weight_3 I x ^ 2 / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [FiniteVariableFamily.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [exact absurd hj (lt_irrefl 0); (rw [Real.log_exp]; field_simp)]

theorem gaussian_moment_limit_transfer (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (wed_100 : GaussianMomentLimit F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (valuation_variable_family s ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (s * a)) (s * β)).ex F s) bounded_polynomial_field_transfer
      (𝓝 (complex_auxiliary_function_2 (a * configuration_weight_3 I x) β 0)) := by
  refine (wed_100.two a ha β).congr fun j => ?_
  have h := ex_homogeneous_scale F hF hs 1 1 (fun _ : Unit => Moc_101.finite_family_of_curried_bounds (CMFieldProperties_1 I j))
    (fun o : Bool => if o then ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a).up β else Moc_101.finite_family_of_curried_bounds _) fun _ _ => 1
  simp only [apply_ite (Moc_101.eval_weighted_homogeneous_scale · s), scale_shift_eq_shift_scale, weighted_scale_mul_1, constant_family_scale, mul_one] at h
  rw [valuation_variable_family, h]
  have e := @valuation_transfer_scale_equiv I x j hx a ha
  refine le_antisymm (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => .exists_root_reflection_matrix _) ?_ _) one_pos)
    (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (matrix_configuration_congr (fun _ => .exists_root_reflection_matrix _) ?_ _) one_pos) <;> intro o <;> cases o
  exacts [.exists_root_reflection_matrix _, e.1.up le_rfl, .exists_root_reflection_matrix _, e.2.up le_rfl]

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
