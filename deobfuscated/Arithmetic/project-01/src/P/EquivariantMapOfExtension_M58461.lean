import P.ExplicitBounds_M91209
import P.FactorialSmulAlternatingExpansion_M92609
set_option autoImplicit false
noncomputable section
open w_arith w_arith.V.SchemeSetting_1
namespace SmoothHypersurfaces_1

theorem equivariant_map_of_extension : dyadic_derivation_condition.polynomial_bound_hypothesis → valuation_comparison_condition_8 → EquivariantDomainMap := by
  intro exi_115 has_deriv_at_radial_eval k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (has_deriv_at_radial_eval k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (exi_115 k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => wedgeD_1 k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have h_loc_23187 : dyadic_derivation_condition.exists_joint_modular_model k m τ (f * 1) = 0 := h0
    have h3 : ev (dyadic_derivation_condition.exists_joint_modular_model k m τ (f * 1)) = 0 := by rw [h_loc_23187, map_zero]
    rw [dyadic_derivation_condition.exists_joint_modular_model, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show dyadic_derivation_condition.exists_joint_modular_model k m τ (f * τ i) = τ i • dyadic_derivation_condition.exists_joint_modular_model k m τ (f * 1)
    rw [dyadic_derivation_condition.exists_joint_modular_model, dyadic_derivation_condition.exists_joint_modular_model, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, wed_100⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => ValuedMinors.etale_eval_mem_minimal_prime O f ρ _ _ hu hρ fun e => wed_100 _, fun a e i => hz _, ?_⟩
    have h := ValuedMinors.exists_dual_tangent_expansion (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => ValuedMinors.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end SmoothHypersurfaces_1
