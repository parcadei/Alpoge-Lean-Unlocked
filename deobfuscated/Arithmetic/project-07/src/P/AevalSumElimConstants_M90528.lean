module
public import P.PolynomialSpecializationCondition_M63833

public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Pol_100

namespace MvPolynomialLift_1

theorem aeval_sum_elim_constants {ι F : Type} [Field F] (T : Finset ι) (x : ι → F) (h : MvPolynomial ι ℤ)
    (H : MvPolynomial (Option T) ℤ) :
    aeval x (aeval (fun o : Option T => o.elim h fun t => X (t : ι)) H) =
      aeval (fun o : Option T => o.elim (aeval x h) fun t => x t) H := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext o
  cases o <;> simp

end MvPolynomialLift_1

theorem multivariate_polynomial_condition_18 : multivariate_relation_condition_13 := by
  intro h_exists_166 h_loc_4808 h_loc_4696 h_arg_9738 h_loc_15349 ι F _ _ _ _ T ρ x h g hx ⟨W, h_ne_zero_699, h_le_8422, hW⟩
  obtain ⟨β, h_ne_zero_173, h_loc_19813, stable_subspace_of_commuting_span⟩ := h_arg_9738 ι T W g h_ne_zero_699 h_le_8422
  obtain ⟨D, hD⟩ := h_loc_4808 ι T ρ
  refine ⟨(split_polynomial_variables_1 T W).coeff β, h_ne_zero_173, h_loc_19813, ?_⟩
  rw [← MvPolynomialLift_1.aeval_sum_elim_constants]
  have key := h_loc_4696 (MvPolynomial ι ℤ) F {i // i ∉ T} (aeval x).toRingHom (fun j => ρ j) (complementary_jacobian T ρ).det D
    (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (split_polynomial_variables_1 T W)) β
    (fun j => hx.1 j j.2) (h_exists_166 ι F T ρ x hx) (fun k j => hD k j) ((h_loc_15349 ι T ρ h W).trans hW)
    (fun β' hβ' => stable_subspace_of_commuting_span β' (support_map_subset _ _ hβ'))
  simpa [coeff_map] using key

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
