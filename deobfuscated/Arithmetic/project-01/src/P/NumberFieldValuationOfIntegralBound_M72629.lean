import P.InseparableResidueComparison_M45289
import P.ExistsCongruentLiftOfSmallCoordinates_M36235

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties_1.E

theorem number_field_valuation_of_integral_bound : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bounded_polynomial_family_lift → local_extension_condition_3 → dedekind_norm_condition_2 := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, int_109, trace_mul_nilpotent_eq_zero, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, spe_100⟩ := NumberFieldValuations.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (eval_eq_zero_of_aeval_eq_zero_of_indep j G) hι (fun t ht => spe_100 t (int_109 t ht)) fun i => (hG i).map j
  rw [NumberFieldValuations.map_polynomial_family_comp, e1] at p1 p2
  obtain ⟨projection_eq_of_bracket_eq_zero, γ₀, -, transpose_mul_form_eq_form_mul⟩ := p2 γ hN trace_mul_nilpotent_eq_zero
  exact ⟨NumberFieldValuations.exists_primitive_residue_multiple _ O F D (fun α => (hF α).1) hα hO, gen (eval_eq_zero_of_aeval_eq_zero_of_indep j G), NumberFieldValuations.coordinate_polynomial_base_change o.exists_ratio_generators O _ _ j e2 G F hg,
    o.finite_ring_condition N _ O _ _ projection_eq_of_bracket_eq_zero (p1 pc), e', γ₀, transpose_mul_form_eq_form_mul⟩

end ProjectiveVarieties_1.E
