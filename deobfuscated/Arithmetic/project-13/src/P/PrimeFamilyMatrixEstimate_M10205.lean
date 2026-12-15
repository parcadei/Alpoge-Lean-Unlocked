module

public import P.FlatTensorRepresentation_M30288
import P.EqOfWeightedSumGe_M69925
import P.FilteredLiftOfDiagonal_M04281
import P.ExistsWeightedLocalFamily_M58270

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations

open ThetaRelationMatrices in
theorem prime_family_matrix_estimate_1 (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (J : prime_measure_space_type indexed_three_by_three_matrix) (log_height_add_le_of_finrank_le : normalized_gap_basis_additivity I E J)
    (hdiag : tensor_representation_integral_matrix_condition I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → prime_measure_space_type indexed_three_by_three_matrix)
    (hq : ∀ ℓ ∈ P, IntegralMatrixBounds I E (q ℓ) J ℓ ∧ matrix_integral_condition I E (q ℓ) ∧ theta_self_pair_eq_twice I E (q ℓ)) (h_loc_6437 : prime_matrix_family_condition I E J P q) :
    ∃ Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix, (∀ ℓ ∈ P, IntegralMatrixBounds I E (Δ ℓ) J ℓ ∧ normalized_gap_basis_additivity I E (Δ ℓ) ∧ tensor_representation_integral_matrix_condition I E (Δ ℓ)) ∧
      prime_matrix_family_condition I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, integral_matrix_criterion I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have con_105 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → configuration_space indexed_three_by_three_matrix} (hx : ∀ j, Local_1 I E (x j)) (β : ρ → ℝ),
      (ThetaRelationMatrices.exists_multiple_of_eigenvalue_mem (normalized_gap_basis_of_forall hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        weighted_bound_submonoid log_height_add_le_of_finrank_le hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨normalized_gap_basis_of_forall hx β⟩, rfl, hW ▸ filtered_lift_of_diagonal hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (normalized_gap_basis_of_forall hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := bounded_correspondence_reduction (B := weighted_bound_submonoid log_height_add_le_of_finrank_le hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => polynomial_list_size (q ℓ))
    (fun ℓ a b => a.algebraic_independent_of_adjoin_eq_top fun hs => b.algebraic_independent_of_adjoin_eq_top fun ht => by
      rw [normalized_gap_basis_comparison, basis_reindex_apply (hmono ℓ), basis_reindex_apply (hmono ℓ), basis_reindex_apply (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.algebraic_independent_of_adjoin_eq_top fun hs => by
      rw [normalized_gap_basis_comparison, basis_reindex_apply (hmono ℓ), basis_reindex_apply (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.algebraic_independent_of_adjoin_eq_top fun hs => by
      obtain ⟨x, β, hx, h⟩ := ThetaRelationMatrices.exists_weighted_local_family hs
      exact ⟨_, _, (con_105 hx β).1, fun ℓ => (basis_reindex_apply (hmono ℓ) _).trans_le ((con_105 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (filtered_lift_rank_le.1 h_loc_6437 _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [basis_reindex_apply (hmono ℓ)])
  let D' : ℕ → PolynomialListBounds I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => polynomial_matrix_weight (D' ℓ), fun ℓ hℓ => ?_, filtered_lift_rank_le.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨integral_matrix_bounds_reweight (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, polynomial_matrix_weight_condition _, fun x β hx => ?_⟩
    refine (gap_bound_eq_of_normalized_basis _ (normalized_gap_basis_of_forall hx β)).trans (eq_of_weighted_sum_ge hw (fun ℓ => ?_) (hB _ (con_105 hx β).1) _)
    rw [← gap_bound_eq_of_normalized_basis (D ℓ) (normalized_gap_basis_of_forall hx β)]
    exact (theta_relations_of_integral_matrix (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (normalized_gap_basis_of_forall hx β)).trans ((con_105 hx β).2 ℓ)
  · refine (hB (ThetaRelationMatrices.exists_multiple_of_eigenvalue_mem hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, gap_bound_eq_of_normalized_basis _ hs]

end Ari_102.FiniteConfigurations
