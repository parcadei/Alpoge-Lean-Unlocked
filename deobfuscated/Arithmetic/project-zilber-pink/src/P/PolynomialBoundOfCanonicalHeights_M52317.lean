import P.CutOutInWeight_M59887
import P.PolynomialExpressionBoundMapOfMonomial_M36673

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
open Matrix Complex Set Sym_100.B Sym_100.MatrixDifferential finite_scale_index.RationalBoxApproximation
open finite_scale_index.analytic_on_complex_ball (local_parameter)

theorem polynomial_bound_of_canonical_heights : number_field_bound_of_point_direction := fun lv fr ho D => by
  obtain ⟨B, T, d, c, c0, ana_103, ⟨E, e⟩, h⟩ := fr D
  have mollify_support_and_fderiv : ∀ (F : Matrix (Fin D.n) (Fin (finite_scale_index.mollify_support_and_fderiv D.L D.y₀)) ℂ) (u : transform_compatible (finite_scale_index.mollify_support_and_fderiv D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  refine ⟨fun y => projection_inverse_identities D B y, fun y u => (h y u).1, fun y F b => ?_, fun Γ le k => ⟨fun f a => ?_, fun f a l ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨w, wei_121, tez_100, -⟩ := ((h y b.1).2.2.2.2.2 F b).2
    refine ⟨w.det⁻¹, inv_ne_zero wei_121, fun Γ k f a => (congrArg f tez_100).trans ?_⟩
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k wei_121), mul_comm]
    exact a.wt _ _ (h y b.1).1 w wei_121
  · obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((analytic_at_matrix_entry ξ).mul (Sym_100.AnalyticCoordinates_1.analytic_on_complex_ball.const _)).wei_100.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩
    · have u' := matrix_action_mem_of_maps_le lv (le v) u
      obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h _ u').2.2.2.2.2 _ (exists_transformed_coordinate_family (algebraic_adjoin_of_dimension_gap lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w wei_121).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (twm_100.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f tez_100.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
  · obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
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
    · obtain ⟨w, wei_121, tez_100, twm_100⟩ := ((h y u).2.2.2.2.2 _ (h y u).1).2
      have o := mul_left_cancel₀ (v y _ (h y u).1).2 (((mollify_support_and_fderiv _ w).symm.trans (congrArg d tez_100.symm)).trans (mul_one _).symm)
      show φ (T (projection_inverse_identities D B y)) / d (projection_inverse_identities D B y) ^ k = _
      rw [(v y _ (h y u).1).1, twm_100.trans o, one_pow, div_one]

end finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
