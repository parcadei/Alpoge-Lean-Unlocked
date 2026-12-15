import P.ValuationDetLeOfSpan_M30825
import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ExistsUniformValuationBoundOfIsAlgebra_M92289
import P.TendstoDiagonalOfUniform_M79850
import P.Matrix_Norm_M80521
import P.AnalyticRealEstimate_M06464

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PolynomialMethods.Z.AnalyticMatrixFunctions
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.canonical_transform finite_scale_index.H Matrix Filter Topology Metric
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)

theorem finite_dimensional_coordinate_algebra {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : holds_after_finite_extension.HomogeneousConePresentation D} {v₀ v₁ : BoundedProjectionData c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (analytic_bound_of_sum : SiegelAnalyticHypotheses i c.N n)
    (weighted_norm_sq_invariant : ∀ t r, differential_height_family_condition D t → r = ε * theta_family_height D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, BoundedPolynomialData D q α ∧ a * theta_family_height D θ 𝒯 y ≤ theta_family_height D θ 𝒯 (aeval_preserves_congruence D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, differential_height_family_condition D t →
    ∃ (α : transform_compatible D.n ℚ) (i₀ : _), BoundedPolynomialData D q α ∧ (∀ j, ‖exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (v : BoundedProjectionData s → BoundedProjectionData c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, projection_growth_bound A i (fun w' => exists_intermediate_field_with_indep_generators θ i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, projection_growth_bound A i (fun w' => v w' j - v₁ j) w x') ∧ theta_family_height D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, -⟩ := finite_scale_index.Z.PolynomialDifferentials_2.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩ _ ⟨(c.bij.1 _ h₀).1, L.mem_derivation_residue_set_top⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [lift_compatibility_of_intertwining, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, family_projection_1, hρ⟩ := eventually_nhds_iff_ball.1 (((finite_scale_index.Z.PolynomialDifferentials_2.analytic_real_estimate D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos family_projection_1, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijective_mul_vec_and_image_cover d.1).1.1),
    L.hom_intertwines_ad d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := weighted_norm_sq_invariant _ _ (PolynomialDifferentials_2.finite_family_condition_mul (PolynomialDifferentials_2.finite_family_condition_mul bounded_relation_complexity_of_section_coordinate ht) g1) rfl
  have E := theta_family_height_pos b (bounded_relation_complexity_of_section_coordinate.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound
  refine ⟨α, i₀, d, p2, fun s A v w x hA wed_100 e0 x1 hj => ?_⟩
  subst e0
  have o := wed_100.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (finite_scale_index.Z.PolynomialDifferentials_2.analytic_real_estimate D c g g1 _ h).1.comp wed_100
  have deformed_anticommutator : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div tendsto_inv_pow_at_top_zero).2 (by linarith)), fun j => projection_bound_congr (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((analytic_bound_of_sum s A w _ r 1 _ hA hz tendsto_inv_pow_at_top_zero r1 le_rfl deformed_anticommutator).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (finite_scale_index.Z.PolynomialDifferentials_2.analytic_real_estimate D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((analytic_bound_of_sum s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ projection_eq_of_bracket_eq_zero (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (transpose_mul_form_eq_form_mul u z).trans' (norm_le_pi_norm _ (I j))) closed_pair_orbit_bound fun j => projection_bound_congr (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, aeval_preserves_congruence]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, aeval_preserves_congruence]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem exists_bounded_siegel_parameter {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, SiegelAnalyticHypotheses i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[2] w := fun w =>
    ⟨_, AckermannBounds_1.reduced_gram_coordinate_bound w, AckermannBounds_1.is_unit_factorial_of_le_1 w, AckermannBounds_1.reduced_gram_coordinate_bound _⟩
  refine ⟨_, (valuation_det_le_of_span (p := AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, analytic_bound_of_sum i N⟩
  iterate 2
    obtain ⟨u, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := k w
    exact le_trans (by nlinarith) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [← Function.iterate_mul, iterate_bound_succ]
  exact (AckermannBounds_1.iterate_le_ackermann _ _).trans (ack_le_ack (by omega) (eventually_cubic_difference_relation (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem analytic_coordinate_principle : absolute_value_comparison_condition_15 := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have power_growth_estimate_of_le_pow := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, weighted_norm_sq_invariant⟩ := I.weighted_norm_sq_invariant
  obtain ⟨n, polynomial_bound_by_sixth_power, analytic_bound_of_sum⟩ := exists_bounded_siegel_parameter (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, bracket_quadratic_form_le, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := finite_dimensional_coordinate_algebra (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 analytic_bound_of_sum weighted_norm_sq_invariant dep
  refine ⟨q, _, B, q0, le_iterate_succ_of_growth g (le_trans (eventually_cubic_difference_relation ?_) (stage_bound_mono_1 (by omega) _)), hB⟩
  have l := le_expanded_bound_of_level_le 2 (R + i + m)
  have k := (exists_uniform_valuation_bound_of_is_algebraic (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((iterate_bound_succ 2 _).ge.trans (graded_bound_le_iterate g (by omega) _))
  have shifted_commutator_sandwich_eq_zero : n * (n * m) ≤ _ := Nat.mul_le_mul polynomial_bound_by_sixth_power (Nat.mul_le_mul polynomial_bound_by_sixth_power ((Nat.le_add_left m _).trans l))
  have mul_106 := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) shifted_commutator_sandwich_eq_zero
  generalize A 2 (R + i + m) = u at *
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have scaled_product_le_scaled_sq : q ≤ F^[2] (R + i + m) := bracket_quadratic_form_le.trans (g.mono (by omega))
  have connected_invariant_open_comparison : F (R + i + m) ≤ F^[2] (R + i + m) := map_mul_eq_trace_mul g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end PolynomialMethods.Z.AnalyticMatrixFunctions
