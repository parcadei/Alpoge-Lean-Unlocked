import P.ProjectiveImageCriterion_M51939

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5.RingExpr (valuation_constant valuation_scale exists_finite_valuation_neighborhood top)

namespace FiniteMatrix_1

variable {P : Type} [Pol_100 P] {V : P → Type}

theorem parametric_polynomial_ite (al : PolynomialPullbackAxioms) {f g : ∀ π (τ : supported_on (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : NaturalScalarFamilyCondition V f) (hg : NaturalScalarFamilyCondition V g) : NaturalScalarFamilyCondition V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf SublatticeShiftAndTailConditions.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg SublatticeShiftAndTailConditions.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem parametric_polynomial_matrix_entry (al : PolynomialPullbackAxioms) {r : P → ℕ} (M : ∀ π (τ : supported_on (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : supported_on (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : NaturalScalarFamilyCondition V fun π τ => M π τ (i π) (j π)) (hp : NaturalScalarFamilyCondition V fun π τ => p π τ (i π)) :
    NaturalScalarFamilyCondition V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact parametric_polynomial_ite al _ hp hM

theorem parametric_matrix_entry_condition (al : PolynomialPullbackAxioms) {r : P → ℕ} (M : ∀ π (τ : supported_on (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : supported_on (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : NaturalScalarFamilyCondition V fun π τ => M π τ (i π) (j π)) (hp : NaturalScalarFamilyCondition V fun π τ => p π τ (j π)) :
    NaturalScalarFamilyCondition V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact parametric_polynomial_ite al _ hp hM

theorem matrix_condition_of_rational_span (al : PolynomialPullbackAxioms) (local_congruence_of_intertwining : RationalSpanRules) : projective_image_intermediate_field_condition := by
  intro P _ V J r A ω hr blo_104 hA hω
  have h1 : Mat_100 V fun π τ => valuation_constant τ.v (A π τ) (ω π τ) :=
    (local_congruence_of_intertwining.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((subgroup_growth_condition.fin hr).subgroup_growth_imp blo_104)
      fun _ _ ρ hρ σ => local_congruence_of_intertwining.mul
        (local_congruence_of_intertwining.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' h_loc_17569 j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp h_loc_17569) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((local_congruence_of_intertwining.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (subgroup_growth_condition.fin (hr.comp hρ)) fun _ _ ρ' h_loc_17569 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_loc_17569) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : Mat_100 V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (local_congruence_of_intertwining.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((subgroup_growth_condition.fin hr).witt_filtration_finset_prod blo_104) fun _ _ ρ hρ q => local_congruence_of_intertwining.mul (local_congruence_of_intertwining.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, local_congruence_of_intertwining.mul (local_congruence_of_intertwining.pow (local_congruence_of_intertwining.max local_congruence_of_intertwining.one h2) hr) (local_congruence_of_intertwining.max local_congruence_of_intertwining.one (local_congruence_of_intertwining.inv h1)), fun p hp => ?_⟩
  simp only [exists_finite_valuation_neighborhood, div_eq_mul_inv]
  exact local_congruence_of_intertwining.mul (local_congruence_of_intertwining.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((subgroup_growth_condition.fin hr).subgroup_growth_imp blo_104).witt_filtration_finset_prod (subgroup_growth_condition.fin hr))
      fun _ _ ρ hρ x => local_congruence_of_intertwining.mul
        (local_congruence_of_intertwining.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' h_loc_17569 j => parametric_polynomial_matrix_entry al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp h_loc_17569) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp h_loc_17569).bounded_sum_sigma_lift fun π => (j π).1))))
        ((local_congruence_of_intertwining.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (subgroup_growth_condition.fin (hr.comp hρ)) fun _ _ ρ' h_loc_17569 j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_loc_17569) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (local_congruence_of_intertwining.inv h1)

theorem finite_condition_of_rational_span (al : PolynomialPullbackAxioms) (local_congruence_of_intertwining : RationalSpanRules) : rational_adjoint_span_of_weights := fun _ _ _ _ _ _ b ξ j hs hw =>
  local_congruence_of_intertwining.pow (local_congruence_of_intertwining.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (subgroup_growth_condition.fin hs) fun _ _ ρ _ l =>
    local_congruence_of_intertwining.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end FiniteMatrix_1

theorem intermediate_polynomial_matrix_bound : intermediate_field_bounds_of_pullback_and_span := fun al local_congruence_of_intertwining => ⟨FiniteMatrix_1.matrix_condition_of_rational_span al local_congruence_of_intertwining, FiniteMatrix_1.finite_condition_of_rational_span al local_congruence_of_intertwining⟩

end w_arith.EffectiveForm_1
