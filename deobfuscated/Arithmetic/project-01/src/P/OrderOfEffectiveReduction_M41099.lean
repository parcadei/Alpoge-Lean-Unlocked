import P.EquivariantRadialContraction_M02876
import P.ExistsQuarticDuplicationMatrix_M24513

set_option autoImplicit false

theorem ProjectiveVarieties_1.W.order_of_effective_reduction : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure → ProjectiveVarieties_1.W.Order := fun o _ _ _ _ _ _ _ _ _ O _ _ m s => bounded_complex_curve_cover.exists_quartic_duplication_matrix o.sat O m rfl (s.integral _ _)
