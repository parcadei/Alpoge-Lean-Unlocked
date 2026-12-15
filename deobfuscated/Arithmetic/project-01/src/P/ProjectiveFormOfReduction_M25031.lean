import P.EquivariantRadialContraction_M02876
import P.ExistsQuarticDuplicationMatrix_M24513
import P.ExistsQuarticDuplicationMatrix_M98380

set_option autoImplicit false

theorem ProjectiveVarieties_1.W.projective_form_of_reduction : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure → ProjectiveVarieties_1.exists_unit_derivation_minor_1 → ProjectiveVarieties_1.W.Order → ProjectiveVarieties_1.W.valuation_extension_bound := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h cont_diff_at_smul_fderiv_apply e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact LocalFieldValuations.exists_quartic_duplication_matrix o.sat o.gen o.cramer o.finite_field_condition_9 o.closure O m (bounded_complex_curve_cover.is_term_prod_1 o.sat m) rfl ir p f p' r G h cont_diff_at_smul_fderiv_apply e
