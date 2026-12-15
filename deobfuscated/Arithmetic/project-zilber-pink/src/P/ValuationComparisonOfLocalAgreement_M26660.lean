import P.HomogeneousTripleComparison_M17705

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem analytic_chart_valuation_comparison (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {M : ℕ} {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : WittCoordinateLift (g + r)}
    (h : lie_subspace_compatible 𝔨 p) (hp' : p' ∈ theta_coordinate_value_pow_four_transform g r) (h1 : analytic_sequence_of_auxiliary_hypotheses 𝔨 p ⊆ D.map_aeval_eq_zero_of_ker_le p') (h2 : dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p') p' = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p) :
    eval_eq_sum_of_degree_cover 𝔨 p ≤ eval_eq_sum_of_degree_cover (witt_lie_lift 𝔲 p) p := by
  have : Countable (upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.module_condition_1 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : iterated_ratio_analytic_criterion g r M => ((transfer_lie_bounds G l (germ_computable_of_mem l γ.2) (witt_lift_action_compatible G l (germ_computable_of_mem l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, le_one_sub_inv_mul⟩, iterate_two_pow_le_ack, -, -, -, -⟩⟩ := l.admissible_continuity g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, evr_100⟩ := l.finite_analytic_condition_6 g r _ U Φ (Set.range fun γ : iterated_ratio_analytic_criterion g r M => analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 (arithmeticAction_1 γ.1.1 p')) (arithmeticAction_1 γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) iterate_two_pow_le_ack (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).exists_spanning_field_generators l, rfl⟩)
    (le_one_sub_inv_mul.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (le_one_sub_inv_mul.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [le_one_sub_inv_mul] at evr_100
  have blm_100 := (t γ).1 (m _ hp')
  have def_100 := blm_100.mem_auxiliary_sequence_of_small_range.1 (evr_100 (mem_analytic_sequence_of_transform _ h.1))
  have par_102 := ((l.analytic_continuity_2 g r _ _ (def_100.exists_spanning_field_generators l)).2.2.2.1 _ ((m _ h.1).exists_spanning_field_generators l)).2.2.2.1.2 (((blm_100.twice_valuation_bound_eq_lift_add_finrank l def_100).trans
    ((t γ).2.2.trans h2)).trans_le (dyadic_bound_mono (le_inf (sup_le (def_100.transform_subobject_le_lie l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (evaluation_bound_mono inf_le_left p) (compatible_lie_subspaces l h ((m _ h.1).exists_spanning_field_generators l)
    (evr_100.trans ((blm_100.chart_fiber_eq def_100).ge.trans par_102)))).ge.trans (evaluation_bound_mono inf_le_right p)

theorem constant_on_ball_of_arithmetic_orbit {n : ℕ} {T : ℂ → WittCoordinateLift n} (h : DifferentiablePointGerm (exists_uniform_residue_bound T)) {s : WittCoordinateLift n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : GermExpressionBound n, arithmeticAction_1 γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (upper_half_plane_relation n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : GermExpressionBound n => arithmeticAction_1 γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem coordinate_eq_block_trace {n : ℕ} (L : upper_half_plane_relation n ℤ) (Δ : WittCoordinateLift n) :
    ∑ j : double_block_equiv n, (L (.inr j.2) (.inl j.1) : ℂ) * zpow_mul_mem_padic_int_iff Δ j = (toC (exists_derivation_over_algebraic_extension L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, exists_derivation_over_algebraic_extension, zpow_mul_mem_padic_int_iff]
theorem valuation_comparison_of_local_agreement {n : ℕ} {L : upper_half_plane_relation n ℤ} {Y : upper_half_plane_relation n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (exists_derivation_over_algebraic_extension L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, exists_derivation_over_algebraic_extension] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end is_admissible_matrix
