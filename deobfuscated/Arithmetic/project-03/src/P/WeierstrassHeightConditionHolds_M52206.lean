import P.HasDerivAtChartAffineLine_M36279
import P.EvalSmulOfHomogeneousTernary_M14877
import P.WeightedHomogeneousNegCoordinate_M57189
import P.ProjectiveWeierstrassPolynomialPrime_M92348

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual int_106

theorem weierstrass_height_condition_holds : weierstrass_height_condition_26 := by
  intro K _ W _
  haveI : (W.baseChange Alg_100).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K Alg_100)).IsElliptic
  obtain ⟨hprime, h_mem_816, hsmooth, h_loc_2432⟩ := projective_point_condition_holds_1 (W.baseChange Alg_100)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (projective_weierstrass_criterion.weierstrass_criterion_of_smoothness hprime h_mem_816 hsmooth).equivariant_addition_criterion
    (has_projective_point_holds (W.baseChange Alg_100) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, projective_weierstrass_criterion.dimension_one_of_four_two_torsion_points A θ h_loc_2432,
    fun R _ e y hy => (hA R e y hy).trans (projective_weierstrass_criterion.weierstrass_consequence_of_primality hprime h_mem_816 hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
