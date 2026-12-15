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
    (hq : ∀ ℓ ∈ P, IntegralMatrixBounds I E (q ℓ) J ℓ ∧ matrix_integral_condition I E (q ℓ) ∧ theta_self_pair_eq_twice I E (q ℓ))
    (h_loc_6437 : prime_matrix_family_condition I E J P q) :
    ∃ Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix, (∀ ℓ ∈ P, IntegralMatrixBounds I E (Δ ℓ) J ℓ ∧ normalized_gap_basis_additivity I E (Δ ℓ) ∧ tensor_representation_integral_matrix_condition I E (Δ ℓ)) ∧
      prime_matrix_family_condition I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, integral_matrix_criterion I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := bounded_correspondence_reduction (B := weighted_bound_submonoid log_height_add_le_of_finrank_le hdiag W) hw
    (fun ℓ => polynomial_list_size (q ℓ))
    (fun ℓ a b => a.algebraic_independent_of_adjoin_eq_top fun hs => b.algebraic_independent_of_adjoin_eq_top fun hs' => by
      simpa only [normalized_gap_basis_comparison, basis_reindex_apply (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.algebraic_independent_of_adjoin_eq_top fun hs => by
      simpa only [normalized_gap_basis_comparison, basis_reindex_apply (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.algebraic_independent_of_adjoin_eq_top fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := ThetaRelationMatrices.exists_weighted_local_family hs
      refine ⟨ThetaRelationMatrices.exists_multiple_of_eigenvalue_mem (normalized_gap_basis_of_forall hx β), ∑ j, β j,
        ⟨⟨normalized_gap_basis_of_forall hx β⟩, rfl, filtered_lift_of_diagonal hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [basis_reindex_apply (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (normalized_gap_basis_of_forall hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (filtered_lift_rank_le.1 h_loc_6437 a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [basis_reindex_apply (hm ℓ ℓ.2)])))
  let D' : ℕ → PolynomialListBounds I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, Bou_100 (polynomial_list_size (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : prime_matrix_family_condition I E J P fun ℓ => polynomial_matrix_weight (D' ℓ) := filtered_lift_rank_le.2 fun s hs r hr =>
    (hB (ThetaRelationMatrices.exists_multiple_of_eigenvalue_mem hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [gap_bound_eq_of_normalized_basis _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * polynomial_matrix_weight (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨integral_matrix_bounds_reweight (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, polynomial_matrix_weight_condition _,
    fun x β hx => ?_⟩, hS⟩
  have hd := normalized_gap_basis_of_forall hx β
  refine eq_of_weighted_sum_ge hw (t := fun ℓ : P => polynomial_matrix_weight (D' ℓ) (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((theta_relations_of_integral_matrix (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (filtered_lift_rank_le.1 hS _ hd (W * ∑ j, β j) (hW ▸ filtered_lift_of_diagonal hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end Ari_102.FiniteConfigurations
