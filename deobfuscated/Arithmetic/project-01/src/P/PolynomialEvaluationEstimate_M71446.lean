import P.LogResidueNormAndArithmeticBounds_M47644
import P.BinaryExponentsSumEqDegree_M66907
import P.BivariateSpecializationEqSum_M17721

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial w_arith.ridout_form_condition

namespace exists_witt_parameters_with_distinct_residues

theorem eval_zero_one_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    eval ![0, 1] (map f G) = f (eval ![0, 1] G) := by
  rw [eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

end exists_witt_parameters_with_distinct_residues

open exists_witt_parameters_with_distinct_residues in
theorem polynomial_evaluation_estimate_1 : exists_witt_parameters_with_distinct_residues := by
  intro F _ _ p _ σ q G h_loc_24364 u w hq hG hrel hg hΔ
  have exi_115 : eval_bivariate (map σ G) 0 1 = σ (eval ![0, 1] G) := eval_zero_one_map σ G
  have is_unit_of_matrix_base_change : u.map σ * bivariate_specialization (map σ G) + w.map σ * Polynomial.derivative (bivariate_specialization (map σ G)) =
      Polynomial.C (σ h_loc_24364) := by
    rw [has_bounded_height_point.bivariate_specialization_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrel, Polynomial.map_C]
  obtain ⟨θ, hinj, hfac⟩ := witt_linear_factorization p q (map σ G) hq (hG.map σ) (exi_115 ▸ hg) (σ h_loc_24364) (u.map σ) (w.map σ) hΔ is_unit_of_matrix_base_change
  exact ⟨θ, hinj, by rw [hfac, exi_115]; rfl⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
