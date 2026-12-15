import P.AdjointInvariantProjector_M89331
import P.DifferentialAnticommutesWithAction_M59695
import P.HeightGrowthBoundsMono_M77963
import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.ExistsFractionOfAdjoinEq_M67010
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.AnalyticCoordinates_2
open Matrix finite_scale_index finite_scale_index.IsHypersurfacePresentation Filter PolynomialMethods.K
variable {D : IsHypersurfacePresentation} {R b : ℕ}

theorem period_index_le_exp (c : holds_after_finite_extension.HomogeneousConePresentation D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem exists_partial_specialization_lift {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : HeightGrowthBounds D R) (l : A 81 R ≤ b)
include h l
theorem frame_residual : ‖D.y₀‖ ≤ b := by
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (multivariate_polynomial_condition_29.prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (unary_relation_complexity_bound (coordinate_row_pairing h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (NumberFieldPolynomials_5.iterate_bound_add.trans_le l) (u := b))
theorem uniform_points_of_dehomogenization_2 (c : holds_after_finite_extension.HomogeneousConePresentation D) (hB : dependent_automorphy_entries ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := automorphic_norm_condition.coordinate_row_pairing box_parametrization_principle.local_height_condition_holds_3 h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  have : ScaleDominates (coordinate_row_pairing h.1) c.N 0 := ⟨(period_index_le_exp c).trans h.2.1.1⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h.1) c.B 1 := ⟨fun y => (BoundedProjectionData.reindex_bounded_family (K := ℝ) (s := coordinate_row_pairing h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h.1) (D.pm D.y₀) 10 := ⟨exists_uniform_bound_of_small_sq_integral _ 10⟩
  obtain ⟨G, k⟩ := fib_100.Ab.exists_fraction_of_adjoin_eq c L.lie_norm_bound L.lie_matrix_norm_bound analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients
  rw [c.op.2.2.2.2] at k
  exact multivariate_polynomial_condition_29.prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (unary_relation_complexity_bound (coordinate_row_pairing h.1) 80)
    ((exists_partial_specialization_lift _ _).mono fun u v => ⟨G, k, v⟩) (NumberFieldPolynomials_5.iterate_bound_add.trans_le l) (u := b)
theorem adjoint_projection_criterion (Y τ H : transform_compatible D.n ℂ) [BoundedProjectionData ℝ (coordinate_row_pairing h.1) Y 30] [BoundedProjectionData ℝ (coordinate_row_pairing h.1) τ 30] [BoundedProjectionData ℝ (coordinate_row_pairing h.1) H 30] {e Ψ : transform_compatible D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : transform_compatible D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := automorphic_norm_condition.coordinate_row_pairing box_parametrization_principle.local_height_condition_holds_3 h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  have u := (L.killing_det_ne_zero (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := multivariate_polynomial_condition_29.prime_of_automorphism_compatibility (NumberFieldPolynomials_5.exi_138 (j := 80) h.1) (S := fun u => ∃ e Ψ Z : transform_compatible D.n ℂ, (scaled_mul_mem_filtration D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (unary_relation_complexity_bound (coordinate_row_pairing h.1) 80)
    ((exists_partial_specialization_lift _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (NumberFieldPolynomials_5.iterate_bound_add.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem analytic_polynomial_compatibility (F : ℕ → ℕ) : polynomial_differentiability_condition_2 F := fun tr dyadic_quadratic_valuation_bound g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := multivariate_polynomial_condition_29.height_growth_bounds_iterate g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (multivariate_polynomial_condition_29.iterate_mono_3 g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (multivariate_polynomial_condition_29.iterate_le_of_le_ninety_nine g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := uniform_points_of_dehomogenization_2 h1 l1 c hc.1
  have exists_subst_hom_preserving_constant := multivariate_polynomial_condition_29.height_growth_bounds_mono_1 h (multivariate_polynomial_condition_29.iterate_le_of_le_ninety_nine g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := dyadic_quadratic_valuation_bound D
  have : DomainScaleBound (coordinate_row_pairing h1.1) D 0 := ⟨h1⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h1.1) (D.pm D.y₀) 10 := ⟨exists_uniform_bound_of_small_sq_integral _ 10⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.exi_101 D.y₀)) 30 := ⟨exists_uniform_bound_of_small_sq_integral _ 30⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨exists_uniform_bound_of_small_sq_integral _ 30⟩
  have : BoundedProjectionData ℝ (coordinate_row_pairing h1.1) (D.complex_structure_intertwine D.y₀) 30 := ⟨exists_uniform_bound_of_small_sq_integral _ 30⟩
  exact ⟨⟨⟨exists_subst_hom_preserving_constant.1, exists_subst_hom_preserving_constant.2.1⟩, us D R b h (multivariate_polynomial_condition_29.iterate_le_of_le_ninety_nine g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from exists_subst_hom_preserving_constant.1)) (adjoint_mem_and_neg_eigenvalue.AnalyticCoordinates_2.vanishing_form_nonneg u _))⟩, ⟨c, P, p⟩, c2.1, ⟨frame_residual h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) multivariate_polynomial_condition_29.annihilator_bound_pos.le).trans_eq (mul_inv_cancel₀ (a := multivariate_polynomial_condition_29.exi_101 b y) multivariate_polynomial_condition_29.annihilator_bound_pos.ne'))⟩, adjoint_projection_criterion h1 l1 _ _ _ m⟩

end PolynomialMethods.AnalyticCoordinates.AnalyticCoordinates_2
