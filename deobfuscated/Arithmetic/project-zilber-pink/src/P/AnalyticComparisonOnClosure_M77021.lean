import P.ImageSubspaceLeEvaluation_M30945
import P.FinrankAdjoinLeCardOfGaloisLabels_M56490
import P.IsIntegralOfPrimeLocalTests_M89906

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.MultivariatePolynomialRelations
open Matrix Complex SiegelGeometry Filter Topology Metric MvPolynomial is_admissible_matrix.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open differentiable_function_integral_estimate (witt_coordinate_lift_condition period_matrix_condition Ari_100 rep_top_eq_smul)
open PolynomialMatrix_4 (E)
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

def rational_section_bound (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, period_matrix_bound_3 c T → SmallRangeSequence 𝔥 T → PolynomialExpressionBound 𝔥 N →
  ∃ h : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    exists_uniform_bound_of_small_sq_integral 𝔥 = Submodule.span ℂ (Set.range fun k => toC (exists_derivation_over_algebraic_extension (h k)))

def matrices_over_subring (a b R : ℕ) : ℕ := PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (a + 40) (b + a + E 9 R)
theorem analytic_comparison_on_closure (cn : period_matrix_condition) {M R : ℕ} (height_succ_le_pow_two : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (WittCoordinateLift (g + r))) (v : WittCoordinateLift (g + r) → ι → ℤ) (f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ double_block_equiv (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, differentiable_function_integral_estimate.SquareCornerBounds R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (zpow_mul_mem_padic_int_iff p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    matrices_over_subring (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → WittCoordinateLift (g + r)) (d : ℂ → ι → ℂ), witt_curve_condition_1 T ∧ DifferentiablePointGerm d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ complex_family_growth 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (zpow_mul_mem_padic_int_iff (T t))) (Q l) = 0 :=
  cn g M height_succ_le_pow_two r R exists_common_period_mod_ideal δ e ι L β Y S v f Q
attribute [local irreducible] matrices_over_subring

theorem parametric_polynomial_of_valuation_growth (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (cn : period_matrix_condition) {M R₀ δ m e : ℕ} (height_succ_le_pow_two : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R₀) {𝔲 : Sub r}
    {D : dist_le_of_observable_family_close g r M 𝔲} (ha : D.NaturalScalarFamilyCondition) {W : Set (WittCoordinateLift (g + r))} {β : Type} {f : β → MvPolynomial (is_admissible_complex_matrix g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : rational_section_bound (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : WittCoordinateLift (g₁ + r₁)}
    (hs : period_matrix_bound_3 c s) {k N : ℕ} {Y : ℝ} (mixed_anticommutator_eq_scaled_delta : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (WittCoordinateLift (g + r))}
    (hS : ∀ p ∈ S, (witt_coordinate_lift_condition p ∧ period_matrix_bound_3 c p) ∧ p ∈ W ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p) = k ∧ ∃ 𝔥, SmallRangeSequence 𝔥 (polynomial_sum_bound s p) ∧ PolynomialExpressionBound 𝔥 N ∧
      finite_evaluation_comparison (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound s p) = μ ∧ matrix_comparison_of_valuative_condition (exists_uniform_bound_of_small_sq_integral 𝔥) (polynomial_sum_bound s p) = μ' ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, SmallRangeSequence 𝔥 (polynomial_sum_bound s T) → T ∈ D.map_aeval_eq_zero_of_ker_le p)
    (hC : matrices_over_subring (Fintype.card (transform_bivariate (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → WittCoordinateLift (g + r), T 0 ∈ S ∧ witt_curve_condition_1 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, lie_subspace_compatible 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) → complex_family_growth (1 + dyadic_quadratic_valuation_bound (𝔩 ⊓ witt_lie_lift 𝔲 (T 0)) (T 0)) (exists_uniform_residue_bound T) := by
  classical
  obtain ⟨L, R, hypersurface_presentation_inr, hR⟩ := exists_bounded_defining_equations (g₁ + g + (r₁ + r)) μ μ' (power_series_order_ideal (g₁ + g + (r₁ + r)) × power_series_order_ideal (g₁ + g + (r₁ + r)))
  have rk := (l.admissible_matrix_differential (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.analytic_continuity_1 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack using fun p hp => (hS p hp).2.2.2
  choose! H evr_100 blm_100 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, exists_limit_polynomial_system (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = exists_uniform_bound_of_small_sq_integral (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (blm_100 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (zpow_mul_mem_padic_int_iff (polynomial_sum_bound s p))) (R i) = 0) →
      SmallRangeSequence (𝔥 p') (polynomial_sum_bound s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', le_one_sub_inv_mul p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (transform_bivariate (g₁ + g + (r₁ + r)) ⊕ double_block_equiv (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) q = Sum.elim d (zpow_mul_mem_padic_int_iff (polynomial_sum_bound s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (cone_add_add_swap g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩, ⟨0, by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩, ⟨0, by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩,
      ⟨X (.inr (i, j)), by simp [polynomial_sum_bound, zpow_mul_mem_padic_int_iff]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (zpow_mul_mem_padic_int_iff T)) (bind₁ q (R i)) = eval (Sum.elim d (zpow_mul_mem_padic_int_iff (polynomial_sum_bound s T))) (R i) := fun d T i => by
    simp only [eval_bind_2, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_criterion_of_valuation_bounds⟩ := analytic_comparison_on_closure cn height_succ_le_pow_two exists_common_period_mod_ideal δ e (transform_bivariate (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) mixed_anticommutator_eq_scaled_delta) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (total_degree_bind_le_mul_1 (hypersurface_presentation_inr i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (le_one_sub_inv_mul p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast evr_100 p hp x.1 x.2.1 x.2.2) mixed_anticommutator_eq_scaled_delta⟩) hC
  clear hC cn exists_common_period_mod_ideal height_succ_le_pow_two mixed_anticommutator_eq_scaled_delta evr_100 ms dq hypersurface_presentation_inr hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have polynomial_elimination_of_local_criteria := fun t ht i => (ev _ _ i).symm.trans ((polynomial_criterion_of_valuation_bounds t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (polynomial_criterion_of_valuation_bounds t ht).1, valuation_extension_of_approximation, fun 𝔩 e1 e2 =>
    family_growth_of_difference_mem G c2 c1.1 curve_point_bound_of_auxiliary_bounds (U := eval_eq_sum_of_degree_cover (𝔩 ⊓ witt_lie_lift 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← integer_ring_criterion_of_saturation]; exact polynomial_elimination_of_local_criteria 0 z0 i
  obtain ⟨𝔨, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := (l.analytic_continuity_1 g₁ r₁ g r).2.2.1 _ _ _ g1
  have polynomial_bound_of_joint_filtration := dist_le_of_observable_family_close.finrank_eq_lift_bound l ha (hS _ hp).1.1.1
  have determinant_bounds_of_local_subgroups := dist_le_of_observable_family_close.finrank_eq_lift_bound l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at polynomial_bound_of_joint_filtration
  rw [(hS _ hp').2.2.1] at determinant_bounds_of_local_subgroups
  rw [((l.analytic_continuity_2 g r _ _ e1).2.2.2.1 _ ((((l.module_condition_1 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.exists_spanning_field_generators l)).2.2.1]
  refine ⟨difference_mem_degree_cover l h e1 e2, analytic_chart_valuation_comparison G l D g2 (hS _ hp').1.1.1 (fun T hT => iterate_two_pow_le_ack p' hp' T hT.1 (lift_compatibility_of_intertwining.le hT)) (determinant_bounds_of_local_subgroups.symm.trans polynomial_bound_of_joint_filtration)
    ((level_subgroup_of_matrix_and_polynomial Δ).2 (image_subspace_le_evaluation _ _ ?_))⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((shifted_commutator_sandwich_eq_zero _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (polynomial_sum_bound 0 Δ) (fun i => by
      rw [← integer_ring_criterion_of_saturation]
      exact polynomial_sum_differential h s (R i) fun t ht => polynomial_elimination_of_local_criteria t ht i) _ g1.2.2 mul_106
  rwa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Submodule.smul_mem_iff _ (by simp)] at this

end is_admissible_matrix.MultivariatePolynomialRelations
