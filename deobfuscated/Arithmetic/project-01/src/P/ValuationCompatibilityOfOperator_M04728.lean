import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsBoundedReductionOfLocalBounds_M60710
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace ProjectiveVarieties_1

theorem valuation_compatibility_of_operator : ReductionAndAtlasHypotheses → rank_one_valuation_condition → operator_compatibility → quotient_jacobian_det_identity → abs_valuation_compatibility_1 := by
  intro _ exists_injective_partition_area_formula null matrix_coordinate_polynomial_of_nondegenerate k L ι _ _ _ _ _ _ B _ z D g fg tb du weierstrass_invariants_and_torsion_mem
  by_cases symmetric_shear_conjugation : g = 0
  · exact ⟨0, fun V Θ _ => by simp [symmetric_shear_conjugation]⟩
  obtain ⟨Δ, q, m, u, a, R, h_ne_zero_33, cd, fr⟩ := matrix_coordinate_polynomial_of_nondegenerate k L ι B z D g fg tb du weierstrass_invariants_and_torsion_mem symmetric_shear_conjugation
  refine AnalyticComposition.prime_specialization_of_uniformizer z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => exists_injective_partition_area_formula ι W U _ m) (fun U => null ι U _ fun e =>
    h_ne_zero_33 (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end ProjectiveVarieties_1
