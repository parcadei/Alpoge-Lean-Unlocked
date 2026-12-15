import P.IntegralLieBracketBasis_M19799
import P.GradedFractionGenerators_M58596
import P.ExistsGeometricBoundOfGenerators_M57893
import P.ScaledMulMemFiltration_M32929
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.binary_lie_comparison_property
open Matrix finite_scale_index.L
theorem integral_submodule_of_field_condition (base : absolute_value_hypothesis) (alg : alg_of_size_of_invariant_siegel_quot) (sum_range_mul_projector : local_approximation_bound) (lv : F.CanonicalHeights_1) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition) : valued_polynomial_condition_4 := by
  intro D M K _ _ M0 not_countable_image_ball W hW b a ha
  have projection_eq_of_bracket_eq_zero : 0 < 3 * M := by omega
  have exists_monic_division_degree_bound := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) projection_eq_of_bracket_eq_zero exists_monic_division_degree_bound
  obtain ⟨⟨U₀, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, -⟩ := weighted_monomial_mem D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.exists_common_valuation_denominator U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => not_countable_image_ball a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (curve_point_vanishing_of_fiber_hypotheses _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 projection_eq_of_bracket_eq_zero exists_monic_division_degree_bound hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, blm_100, ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, par_102, -, polynomial_matrix_data_1, ideal_polynomial_data⟩ := sum_range_mul_projector D _ _ θ 𝒯 projection_eq_of_bracket_eq_zero exists_monic_division_degree_bound hb _ X
  obtain ⟨_, -, z, map_zeta_ratio_inv_action, -⟩ := par_102 y mixed_anticommutator_eq_scaled_delta y2
  obtain ⟨t1, t2⟩ := polynomial_matrix_data_1 z map_zeta_ratio_inv_action
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 blm_100, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := par_102 x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s mixed_anticommutator_eq_scaled_delta).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (coordinate_bound_of_growth D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show arithmeticAction_1 1 x = exists_congruent_lift_of_small_coordinates ℝ 1 *ᵥ x from rfl, matrix_lift_one, one_mulVec]⟩
  have top := ((lie_normalizer_reduction_1 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show arithmeticAction_1 γ x ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, mem_derivation_residue_set_top⟩)
    have q : exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x' = exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x := congrArg (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := ideal_polynomial_data (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : transform_compatible D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨bracket_quadratic_form_le, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (definable_formula_exists_arrays s t)⟩) a ha) ha)

end finite_scale_index.growth_subalgebra.binary_lie_comparison_property
