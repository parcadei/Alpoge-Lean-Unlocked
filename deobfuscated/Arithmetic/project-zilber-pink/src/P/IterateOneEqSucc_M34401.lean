import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index finite_scale_index.IsHypersurfacePresentation K K.P Filter Matrix
open analytic_on_complex_ball (differential_height_family_condition sum_100)

theorem iterate_one_eq_succ {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem smooth_bounded_iteration {F : ℕ → ℕ} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (g : GradedFractionGenerators F) : smooth_continuity_condition_2 (mem_succ_of_bounded_iteration F) := by
  intro D R b h l
  have := automorphic_norm_condition.coordinate_row_pairing box_parametrization_principle.local_height_condition_holds_3 h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : ContainsSpecialLinear_1 (A 200 R) := (coordinate_row_pairing h.1).definable_vector_combination 200
  have legendre_parameter : A 1 (A 200 R) ≤ b := (iterate_one_eq_succ 200).trans_le ((iterate_mono_3 g R (j := 201) (i := 0) (k := 99)).trans (iterate_le_of_le_ninety_nine g l))
  have d1 : PointedDifferentialAlgebra (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * sum_100 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, differential_height_family_condition D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := unary_relation_complexity_bound (coordinate_row_pairing h.1) 200
  have d2 : PointedDifferentialAlgebra (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * sum_100 D y := unary_relation_complexity_bound (coordinate_row_pairing h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * sum_100 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, differential_height_family_condition D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * sum_100 D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy field_condition_of_dehomogenization_1
    obtain ⟨symmetric_shear_conjugation, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * sum_100 D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * sum_100 D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * sum_100 D y := by gcongr
      _ ≤ u * sum_100 D y := by gcongr
  have r1 := prime_of_automorphism_compatibility B d1 e1 legendre_parameter (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact polynomial_threshold_of_mono B d2 e2 (fun _ _ _ _ tt s y hy field_condition_of_dehomogenization_1 => s y hy (field_condition_of_dehomogenization_1.trans tt)) legendre_parameter (norm_nonneg y) le_rfl y hy le_rfl

end PolynomialMethods.multivariate_polynomial_condition_29
