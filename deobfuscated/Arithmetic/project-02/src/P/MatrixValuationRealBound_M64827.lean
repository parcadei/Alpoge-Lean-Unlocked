import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_real_bound : residue_derivation_compat_of_growth_duality := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.exists_map_of_projective_relations.has_100
  have transfer_invariant_valuation_predicate := T.exists_map_of_projective_relations.form.valuation_independence_1 L Ω F t₀ hB X b S M hM β 1
  have eq_of_power_products_eq := T.loc.local_finite_submodule_condition L Ω F t₀ hB X b
  have complex_differentiable_iff_antilinear_zero : ∀ i a, M.complex_differentiable_iff_antilinear_zero X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, zpow_one]
    exact (eq_of_power_products_eq.1 _ _ (eq_of_power_products_eq.2 S M.toResidueValuationFamily hM.toCompatibleValuationReductions i).1).2 a
  simp only [zpow_one] at transfer_invariant_valuation_predicate
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (transfer_invariant_valuation_predicate _).1]; exact (complex_differentiable_iff_antilinear_zero _ a).trans h.2.1,
      by rw [mul_comm, (transfer_invariant_valuation_predicate _).2.1]; exact (complex_differentiable_iff_antilinear_zero _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := T.exists_map_of_projective_relations.integral_matrix_condition_23 Ω F X x _ (x.rec_101 hC.algebraic_extension_condition_3)
    have := (curve_point_vanishing_of_fiber_hypotheses 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (.inr ((T.loc.exists_finite_bihomogeneous_relations L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, wed_100, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.filtration_data_of_injective_cast, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.discriminant_error_control L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, AnalyticLocalSection.gen, if_pos h] at this
    rw [AnalyticLocalSection.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.adjoint_mem_iff.mpr hn)
  rw [(T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v wed_100) wed_100, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end w_arith.ValuedFieldExtensions_5.Loc
