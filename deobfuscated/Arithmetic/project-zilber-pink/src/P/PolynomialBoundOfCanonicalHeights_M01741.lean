import P.SquareCornerBounds_M00159
import P.PolynomialExpressionBoundMapOfMonomial_M36673

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B
open Matrix Complex Set finite_scale_index finite_scale_index.RationalBoxApproximation Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)

theorem polynomial_bound_of_canonical_heights (lv : F.CanonicalHeights_1) (fr : weighted_irreducibility_automorphism_condition) (ho : analytic_differential_condition_7) : form_zero_locus_characterization := fun D Γ le k Z => by
  obtain ⟨B, T, d, c, c0, ana_103, ⟨E, e⟩, h⟩ := fr D
  have mollify_support_and_fderiv : ∀ (F : Matrix (Fin D.n) (Fin (finite_scale_index.mollify_support_and_fderiv D.L D.y₀)) ℂ) (u : transform_compatible (finite_scale_index.mollify_support_and_fderiv D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f, IsForm_1 D.L D.y₀ Γ k f → (D.DifferentiablePointGerm (fun y => f (projection_inverse_identities D B y)) ∧ AdicLiftingConditions D Γ k (fun y => f (projection_inverse_identities D B y)) ∧
      has_normalized_inverse_data D k fun y => f (projection_inverse_identities D B y)) ∧ ∀ y ∈ D.X, f (projection_inverse_identities D B y) = 0 ↔ ∀ F, IntegralDifferentialBasis D.L D.y₀ y F → f F = 0 := fun f a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_at_matrix_entry ξ).mul (Sym_100.AnalyticCoordinates_1.analytic_on_complex_ball.const _)).wei_100.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := matrix_action_mem_of_maps_le lv (le v) u
      obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h _ u').2.2.2.2.2 _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w wei_121).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (twm_100.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f tez_100.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, wei_121, tez_100, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f tez_100).trans ((mul_eq_zero_iff_right (pow_ne_zero k wei_121)).1 ((a.wt _ _ (h y u).1 w wei_121).trans z))
  have exi_145 : ∀ f, D.DifferentiablePointGerm f → AdicLiftingConditions D Γ k f → has_normalized_inverse_data D k f → ∃ f', IsForm_1 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (projection_inverse_identities D B y) = 0 := by
    rintro f a l ⟨C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((ana_103 F).2 (v y F b).2)).div ((ana_103 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (lifted_basis_of_det_ne_zero b u0)).1, (v y F b).1, mollify_support_and_fderiv, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, tez_100, twm_100⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (le t)) b)
      have a3 : d (exists_congruent_lift_of_small_coordinates ℂ γ * of F :) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y * d F :=
        (congrArg d ((congrArg (exists_congruent_lift_of_small_coordinates ℂ γ * ·) tez_100).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((mollify_support_and_fderiv _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) twm_100.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 wei_121
      have g : ‖((of F)ᴴ * scaled_mul_mem_filtration D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * analytic_on_complex_ball.sum_100 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (finite_scale_index.mollify_support_and_fderiv D.L D.y₀)) ℂ => ‖(Gᴴ * scaled_mul_mem_filtration D.L ℂ * G).det‖) tez_100).trans
          ((Sym_100.MatrixDifferential.sum_100 (projection_inverse_identities D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * scaled_mul_mem_filtration D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, twm_100, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  exact ⟨fun ⟨f, a, e⟩ => ⟨_, (up f a).1.1, (up f a).1.2.1, (up f a).1.2.2, e.trans (Set.ext fun y => and_congr_right fun u =>
    ((up f a).2 y u).symm)⟩, fun ⟨f, a, l, b, e⟩ => (exi_145 f a l b).imp fun f' w => ⟨w.1, e.trans (Set.ext fun y => and_congr_right fun u =>
      (w.2 y u).trans ((up f' w.1).2 y u))⟩⟩
end PolynomialMethods.B
