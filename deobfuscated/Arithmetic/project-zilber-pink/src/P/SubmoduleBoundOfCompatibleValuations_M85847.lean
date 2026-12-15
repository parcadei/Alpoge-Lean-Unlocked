import P.BlockActionEqSumMulVec_M06813
import P.ArithmeticAction_M96474
import P.LieRepresentationOfAdjointGeneration_M35830

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.MatrixRowActions
open Matrix

theorem idempotent_fixed_of_congruence (ad : finitary_prime_condition.integral_field_condition) : continuous_derivative_bound_1 := fun D _ β m ω c =>
  ((finitary_prime_condition.Adj_101.mem_weight_space_iff.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : polynomial_differentiation_condition_1.monomial_parameter_count_condition) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) : exists_multiplier_for_rebased_analytic_tests := by
  intro D y₁ m
  have e := rebase_domain_eq D y₁ m
  obtain ⟨-, -, -, h, j, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := tr (rebase_presentation D y₁ m) D (1 : transform_compatible D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : complex_coordinate_condition D.n ℝ => show (1 : transform_compatible D.n ℝ) * finite_scale_index.ad D.L ℝ x = finite_scale_index.ad D.L ℝ ((1 : transform_compatible D.n ℝ) *ᵥ x) * (1 : transform_compatible D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (uniform_bound_self_adjoint_integral_matrix (rebase_presentation D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (rebase_presentation D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (deriv_eq_sub_base_value y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 derivation_coordinate_eq_sum) k) ((M f).2
    ⟨(show (fun x => f ((1 : transform_compatible D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : matrix_transformation_group D.n) g (y : complex_coordinate_condition D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have coordinate_ratio_bound (h : transform_compatible D.n ℝ) (r : analytic_on_complex_ball.differential_height_family_condition D h) (G : transform_compatible D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.automorphy_factor_pow_ne_zero_and_continuous G y * j y = j (h *ᵥ y) * (rebase_presentation D y₁ m).automorphy_factor_pow_ne_zero_and_continuous G y := by
    subst s
    exact (congrArg (fun x => polynomial_differentiation_condition_1.ad_intertwine_mul_vec D h x * j y) (one_mulVec y)).symm.trans
      ((tensor_valuation_bound h h (show h * (1 : transform_compatible D.n ℝ) = (1 : transform_compatible D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (coordinate_ratio_bound _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (arithmeticAction_1 γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem submodule_bound_of_compatible_valuations (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (ad : finitary_prime_condition.integral_field_condition) (tr : polynomial_differentiation_condition_1.monomial_parameter_count_condition) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (lv : F.CanonicalHeights_1) : weighted_pullback_of_analytic_tests :=
  matrix_submodule_of_extension hc co (move tr cn uniform_bound_self_adjoint_integral_matrix lv) (integral_property_of_matrix_extension hc co (idempotent_fixed_of_congruence ad))
end finite_scale_index.indexed_polynomial_row.MatrixRowActions
