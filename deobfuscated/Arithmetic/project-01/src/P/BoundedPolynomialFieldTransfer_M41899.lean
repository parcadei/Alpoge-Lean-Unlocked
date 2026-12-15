import P.FieldRangeLeOfRatiosGenerate_M86899
import P.EvalSumElimEqAlgebraMapMul_M77763

set_option autoImplicit false
namespace UniformPoints_1.IntermediateFieldPolynomials_1
open MvPolynomial
theorem bounded_polynomial_field_transfer {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : IrreducibleChartCriterion m κ ξ η f) :
    IrreducibleChartCriterion m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => SmoothHypersurfaces_1.EffectiveForm_1.NaturalScalarFamilyCondition C y (φ (η o))) (hypersurface_bound_of_jacobian φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => SmoothHypersurfaces_1.EffectiveForm_1.bounded_family_relation C y (φ (η o))) (valuation_eval_degree_bound φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => SmoothHypersurfaces_1.EffectiveForm_1.bounded_family_relation C y (φ (f o))) (valuation_eval_degree_bound φ (h.2.2.2.2 o))⟩
theorem snd (uniform_points_estimate : UniformPoints_1.weighted_integrality_of_computability) (exists_nonzero_specialization_factor : UniformPoints_1.valuative_field_condition_2) (lq : UniformPoints_1.differential_entries) (intermediate_polynomial_of_extension : UniformPoints_1.branched_fibers_and_lang_failure) (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) (exists_weight_exponent_bounds : UniformPoints_1.idempotent_transform_of_lie_realization) : UniformPoints_1.lattice_pair_integral_polynomial_condition_1 := fun qs => by
  obtain ⟨E, block_matrix_complexity_bound, lq⟩ := lq
  obtain ⟨R, kl⟩ := uniform_points_estimate E block_matrix_complexity_bound
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l adjoin_bound_of_polynomial_relation Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have h_loc_5319 : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : IrreducibleChartCriterion m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [h_loc_5319]
    exact bounded_polynomial_field_transfer φ adjoin_bound_of_polynomial_relation.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have specialize_coefficients : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have f670928 : ∀ i, field_range_le_of_ratios_generate N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ field_range_le_of_ratios_generate N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [field_range_le_of_ratios_generate, Function.comp, map_sum, map_mul]
  have cf := (exists_finite_coefficients_of_mem_adjoin k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => aeval_ad_mul_vec_eq_zero_descends (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [LatticeSpanningWitness, specialize_coefficients, f670928] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [adjoin_bound_of_polynomial_relation.2.2.1.eq_zero_of_aeval_eq_zero Q ((aeval_ad_mul_vec_eq_zero_descends χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (adjoin_bound_of_polynomial_relation.2.2.2.2 u (exists_weight_exponent_bounds k K χ _ _ s r η n m (f u) adjoin_bound_of_polynomial_relation.1 adjoin_bound_of_polynomial_relation.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((aeval_ad_mul_vec_eq_zero_descends φ h_loc_5319 ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((aeval_ad_mul_vec_eq_zero_descends φ h_loc_5319 ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((intermediate_polynomial_of_extension E Ω ℂ (ψ.comp ρ) e).1 b n o (exists_nonzero_specialization_factor E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end UniformPoints_1.IntermediateFieldPolynomials_1
