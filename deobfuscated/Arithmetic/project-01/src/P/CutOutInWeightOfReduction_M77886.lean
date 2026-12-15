import P.EquivariantRadialContraction_M02876
import P.ExistsNormalizedGenericPoint_M22247
import P.AdditionFormulaDerivatives_M36425

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties_1.W

theorem cut_out_in_weight_of_reduction : ReductionAndAtlasHypotheses → SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure → EquivariantRadialContraction → radial_contraction_valued_subfield_condition → CutOutInWeight_1 := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (mv_polynomial_differential_condition.pol_102 hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := eventually_zero_of_wronskian_eq_zero.tangent_finrank_eq_trdeg_of_adjoin_eq_top I
  exact mv_polynomial_differential_condition.prime_specialization_of_uniformizer o.sat o.gen o.local_ratio_and_ne_zero hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end ProjectiveVarieties_1.W
