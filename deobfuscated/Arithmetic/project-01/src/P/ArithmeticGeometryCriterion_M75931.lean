import P.SeparatedBasisData_M52151
import P.EvalSmulOfHomogeneousTernary_M82021
import P.ExIntMul_M55249
import P.ArithmeticHeightConditionHolds_M90061
import P.DifferentiableAtLine_M56379

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldScheme

open MvPolynomial

theorem dependent [Algebra Alg_100 ℂ] {G M : ℕ} {L : Equ_100} [NumberField L] (z : AlgebraicPeriodData G M L) (hz : z.i = exists_valuation_adapted_coordinates L)
    (M₀ : M ≠ 0) (hM : 4 * (polynomial_level_bound G 4).factorial ∣ M) : pol_104 (level_four_theta_coordinate z.Ω) G := by
  intro e
  set d := polynomial_level_bound G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, entry_condition, hQ, wed_100⟩ := plane_point_data.exists_auxiliary_of_orbit_approximation z.exi_130 hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := plane_point_data.exists_fourier_family d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact entry_condition (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using polynomial_specialization_condition_holds_9 G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, exi_109 4 z.Ω (torsion_card_le_degree_pow M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := plane_point_data.exists_separator_over_field z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (plane_point_data.log_height_product_le_sum fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using wed_100 (torsion_card_le_degree_pow M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L Alg_100 (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, exists_valuation_adapted_coordinates] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X Alg_100 (m j)) _
  · have := plane_point_data.normalized_point_product_formula arithmetic_height_condition_holds z.exi_130 hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, exists_valuation_adapted_coordinates, level_four_theta_coordinate, theta_series_summand] using this

end NumberFieldScheme

theorem arithmetic_geometry_criterion_1 : arithmetic_geometry_condition_5 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, NumberFieldScheme.dependent z hz M₀ hM⟩
  exact plane_point_data.homogeneous_tangent_relation (p := exi_109 4 z.Ω) (valuation_comparison_of_linear_forms 4 z.Ω) (plane_point_data.coordinate_condition_of_period_support z.exi_130 (by decide) id)
    (fun n Q => mv_polynomial_property_holds G 4 n z.Ω Q z.exi_130)
    fun a => Function.ne_iff.1 (matrix_condition_of_even four_ne_zero (by decide) z.Ω z.exi_130 a)

end NumberFieldEmbeddings_1.RelativeForm_1
