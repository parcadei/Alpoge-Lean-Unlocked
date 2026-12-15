import P.ArithmeticAction_M56617
import P.LieWordBoundOfInjectiveSumElim_M13999
import P.ExistsResidueSpecialization_M95536
import P.DifferentialRegularityConditionHolds_M06092
import P.UniformLieComparisonHolds_M56286

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3
set_option pp.maxSteps 90
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples toR PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold finite_type_of_open_fiber_point number_field_evaluation_estimate)
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation ThetaLevelHypotheses isi_100 valuative_differential_condition)
open analytic_on_complex_ball (sum_100 local_parameter)
open analytic_on_complex_ball.P (local_parameter_action_1)
open R (real_linear_combination coordinate_map_eq_sum)
open H (weighted_projectors_mul_inverse upper_half_plane_quadruple G complex_line_coefficient coordinate_matrix_linear_map_2 inner_product_bound_pos_2 inner_product_bound_le_one)
open N (real_pair_transform_condition)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {𝒥 f : complex_coordinate_condition D.n ℝ → ℂ}
  {Γ : Subgroup (matrix_transformation_group D.n)} {S : Matrix (power_series_order_ideal g) (Fin g) ℝ}

theorem rho_single {n : ℕ} (v : complex_coordinate_condition n ℝ) : aeval_eq_zero_iff_of_prime_relation 1 v = v := (congrArg (· *ᵥ v) L.trace_ratio_one).trans (one_mulVec v)
theorem eventual_integrality_after_extension (m : y ∈ D.X) : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := ⟨m, rho_single y⟩
theorem compare_scaled_points {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) (c : ℂ) (n : ℕ) : ‖c‖ * ‖v‖ ^ n ≤ ‖fun i => c * v i ^ n‖ := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => ‖v i‖
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [norm_mul, norm_pow]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem iterate_growth_bounds_mono {l : transform_compatible D.n ℚ} {B' : ℕ} (h : IterateGrowthBounds D l r τ B q) (a : B ≤ B') : IterateGrowthBounds D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, is_adjoint_weight_basis.Int_101.matrix_condition_mono h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.exists_common_valuation_denominator.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.fraction_field_evaluation y m v e).imp_right fun b z => (b z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (is_adjoint_weight_basis.Int_101.quadratic_form_nonneg_of_mem m.1 v))⟩
theorem signed_level_realization_mul {Γ' : Subgroup (matrix_transformation_group D.n)} {Y' : ℕ} (L : Sig_100 D Γ Y) (L' : Sig_100 D Γ' Y') : Sig_100 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem field_tower_polynomial_criterion (bounded_aeval_int : SiegelGeometry.absolute_value_hypothesis) (pow_100 : SiegelGeometry.valuation_reduction_principle) : SiegelGeometry.smoothness_condition := SiegelGeometry.differential_regularity_condition_holds_1 bounded_aeval_int pow_100 SiegelGeometry.uniform_lie_comparison_holds
theorem period_map_equivariant (up : signed_level_equivariance) (s : valuative_differential_condition D) (h : IterateGrowthBounds D 1 r τ B q) {N : ℕ} (n : 0 < N) : ∃ Γ Y, Sig_100 D Γ Y ∧ ∀ γ ∈ Γ, ∃ δ : SiegelGeometry.GermExpressionBound g,
    SiegelGeometry.congruent_at_prime N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction_1 γ y) = SiegelGeometry.arithmeticAction_1 δ.1 (τ y) := by
  obtain ⟨c, up⟩ := up D.n g q
  have l : B ≤ B + (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Nat.le_add_right _ _
  exact (up D 1 r τ (B + (scaled_mul_mem_filtration D.L ℤ).det.natAbs) le_rfl s ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (Nat.le_add_left _ _))) (iterate_growth_bounds_mono h l) rfl N n).imp fun _ a => ⟨_, a⟩

variable (h : IterateGrowthBounds D 1 r τ B q)
include h
theorem rat_cast_single_one (m : y ∈ D.X) : τ y ∈ exi_130 g := R.exists_combined_theta_data h (eventual_integrality_after_extension m)
variable (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p b 𝒥)
include exists_rational_intertwiner_of_weight_vanishing
theorem differentiable_germ_witt_comp {u : WittCoordinateLift g → ℂ} (a : SiegelGeometry.witt_function_condition u) : D.DifferentiablePointGerm fun y => u (τ y) := by
  choose f f1 f2 using exists_rational_intertwiner_of_weight_vanishing.integral_of_derivation_valuation_bounds.2
  choose φ p1 p2 using f1
  have e : ∀ y ∈ D.X, τ y = of fun i j => φ i j (D.co D.y₀ y) := fun y m => Matrix.ext fun i j => (f2 i j y (eventual_integrality_after_extension m)).trans (p2 i j y m)
  exact ⟨_, DifferentiableOn.comp a (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (p1 i))
    (Set.forall_mem_image.2 fun y m => Set.mem_of_eq_of_mem (e y m).symm (rat_cast_single_one h m)), fun y m => congrArg u (e y m)⟩

end finite_scale_index.polynomial_differentiation_condition_1.U
