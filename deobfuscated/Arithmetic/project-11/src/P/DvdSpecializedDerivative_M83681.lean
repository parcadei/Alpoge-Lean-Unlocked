import P.Value_M61093
import P.DifferentialHeightData_M79497
import P.ValueDirectSumGeLogCard_M12130
import P.KerCoordinateStrictMonoStep_M96097
import P.MapResidueSpecialization_M87905
import P.PowerBasisReprMul_M74536
import P.AevalTernarySpecialization_M18363
import P.DerivativeResultantNeZeroOfIrreducible_M94642
import P.EvalSmulOfHomogeneousTernary_M93058

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

theorem dvd_specialized_derivative [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : Smooth_1 N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : OrthogonalTripotentDecomposition F, h ∣ exists_residue_specialization (exists_full_root_presentation G u v) (derivative (exists_full_root_presentation G u v)) →
      h ∣ exists_residue_specialization (exists_full_root_presentation G u v) (specialize_bivariate_coeffs_2 (exists_full_root_presentation G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := exists_full_root_presentation G u v
  have hF : CommonFormallyEtaleHypersurfaceChart 1 N G' := etale_chart_of_eval_ne_zero hS.1 hc
  have hΔ : exists_residue_specialization G' (derivative G') ≠ 0 := derivative_resultant_ne_zero_of_irreducible hF.monic (separable_full_root_presentation hS hc)
  obtain ⟨j, hj, h_loc_6635⟩ := singular_chart_discriminant_criterion hF hΔ (fun x y z hp => chart_derivative_ne_zero hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have exists_weighted_homogeneous_monic_relation : (exists_residue_specialization G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      Curves_1.resultant_derivative_homogeneous hF
  have h0 : h.totalDegree = 0 := by
    refine homogeneous_vanishing_on_projective_roots exists_weighted_homogeneous_monic_relation hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [map_residue_specialization_1 _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (specialization_zero_iff_common_root (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact h_loc_6635 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
