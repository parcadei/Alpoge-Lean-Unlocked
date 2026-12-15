import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

theorem matrix_subextension_bound : relative_height_bound := by
  intro hdiff hchain L K _ _ _ _ E p m τ g S hτ hreg
  obtain ⟨t, c, z, hc, hz, hω⟩ := hreg
  choose j h_loc_11716 hjm using fun a e => hchain L K E p τ (z a e) hτ
  obtain ⟨padic_field_derivation, hD0⟩ := (hdiff L E p).1 τ hτ.1
  obtain ⟨ev, exi_115⟩ := (hdiff L E p).2.2 m padic_field_derivation
  have stable_subspace_of_commuting_span : row_100 padic_field_derivation τ = 1 := by
    unfold row_100
    rw [show (Matrix.of fun a i => padic_field_derivation a (τ i)) = 1 from by
      ext a i; simp [hD0, Matrix.one_apply]]
    exact Matrix.det_one
  have hT : ev (PiTensorProduct.tprod E fun _ : Fin m => wedgeD_1 L p τ) = 1 := by
    rw [exi_115 (fun _ => τ)]; simp [stable_subspace_of_commuting_span]
  have hza : ∀ a, ev (PiTensorProduct.tprod E fun e => wedgeD_1 L p (z a e)) = ∏ e, j a e := by
    intro a
    rw [show (fun e => wedgeD_1 L p (z a e)) = fun e => j a e • wedgeD_1 L p τ from funext (h_loc_11716 a),
      MultilinearMap.map_smul_univ, map_smul, hT, smul_eq_mul, mul_one]
  have key : g = ∑ a, c a * ∏ e, j a e := by
    have h := congrArg ev hω
    simp only [exists_joint_modular_model, map_smul, map_sum, hT, hza, smul_eq_mul, mul_one] at h
    exact h
  refine ⟨t, c, z, hc, hz, fun D => ?_⟩
  have h_loc_19696 := congrArg (fun x : E => (x : K)) key
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul,
    IntermediateField.coe_prod] at h_loc_19696
  simp only [hjm, Finset.prod_mul_distrib]
  rw [h_loc_19696, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end w_arith.ValuedFieldExtensions_1
