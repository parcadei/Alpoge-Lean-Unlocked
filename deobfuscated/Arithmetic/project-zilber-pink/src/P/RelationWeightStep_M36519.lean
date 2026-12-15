import P.ModularBasisMatrixCondition_M55909

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1 MetricCone

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def relation_term_coordinate_indicator (n : ℕ) (β : PolynomialElimination_2.RelationTerm dep) : G.NormalizedWeightCoordinates dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem relation_weight_step (n : ℕ) :
    G.wt dep (n := n) (exists_bounded_eliminant_of_invariant_family (∅ : Finset (PolynomialElimination_2.RelationTerm dep))) 0 = 0 := by
  funext q
  simp [G.wt, exists_bounded_eliminant_of_invariant_family]

private theorem relation_weight_of_not_mem (n : ℕ) {β : PolynomialElimination_2.RelationTerm dep} {T : Finset (PolynomialElimination_2.RelationTerm dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (exists_bounded_eliminant_of_invariant_family (insert β T)) 0 = relation_term_coordinate_indicator n β + G.wt dep (exists_bounded_eliminant_of_invariant_family T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, exists_bounded_eliminant_of_invariant_family, relation_term_coordinate_indicator, hβ, G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension]
  · cases b <;> simp [G.wt, exists_bounded_eliminant_of_invariant_family, relation_term_coordinate_indicator, hγ, G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension]

private theorem submatrix_eq_witt_coordinate_row {p : ℕ} [Fact p.Prime] (y : ι → witt_vector_ring p) (β : PolynomialElimination_2.RelationTerm dep) :
    (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α : G.NormalizedWeightCoordinates dep => Pi.single α (1 : witt_vector_ring p))).submatrix
      (fun _ : Unit => (β, false)) id = witt_coordinate_row β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.exists_fraction_of_adjoin_eq, witt_coordinate_row, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain]
  · cases b <;> simp [G.exists_fraction_of_adjoin_eq, witt_coordinate_row, G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain, hγ]

private theorem coordinate_row_eq_single (n : ℕ) (β : PolynomialElimination_2.RelationTerm dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => relation_term_coordinate_indicator n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [relation_term_coordinate_indicator, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem prime_residue_matrix_condition_1 : witt_relation_value_insert := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj exists_nonsingular_derivative_matrix hE hw
  have cone : ∀ T, witt_relation_value_1 ξ E y T =
      ξ E (Matrix.of (G.exists_fraction_of_adjoin_eq dep y fun α : G.NormalizedWeightCoordinates dep => Pi.single α (1 : witt_vector_ring p))) (G.wt dep (exists_bounded_eliminant_of_invariant_family T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, relation_weight_step]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.NormalizedWeightCoordinates dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [exists_nonsingular_derivative_matrix.smul E _ 0 0 hE hw, MetricCone.nnreal_zero_smul]
  · rw [cone, cone, relation_weight_of_not_mem n hβ, exists_nonsingular_derivative_matrix.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.NormalizedWeightCoordinates dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [exists_nonsingular_derivative_matrix.sub E _ i _ hE hw]
    · rw [← submatrix_eq_witt_coordinate_row y β, ← coordinate_row_eq_single n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [relation_term_coordinate_indicator]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
