module
public import P.ExistsCommonNumberField_M43572
public import P.AugmentedWeightEq_M13215
public import P.AevalMemWeightFiltration_M62998

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_estimate_holds_1 : witt_substitution_filtered_reduction := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA h_loc_8860 h_loc_14065 homogeneous_pred _ _ h_loc_14898 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, h_le_4957⟩ := polynomial_filtration_estimate_1 p n d t R F A E hF hA h_loc_14065
  obtain ⟨h_loc_379, h_loc_18107⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 a), monomial a (Q.coeff a) with h_loc_6632
  set TaylorCoefficient := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + TaylorCoefficient := by
    rw [h_loc_6632, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have h_monic_17 : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : Mat_100 (fun _ : Option (Fin 3) => n))
      (c : PrimeLocalAnalysis.padic_matrix_set_transform p), P (finrank_adjoin_le_card_of_galois_labels p ω a) →
      ∀ b ∈ (monomial a c : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Option (Fin 3) => n)).support, P (finrank_adjoin_le_card_of_galois_labels p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have h_loc_4725 : Qh ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E := by
    rw [h_loc_6632]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weighted_polynomial_subspace_iff.2 (h_monic_17 _ (· = E) a _ (mem_weighted_polynomial_subspace_iff.1 h_loc_379 a (Finset.mem_filter.1 ha).1))
  have h_loc_23285 : Qh ∈ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) augmented_weights_1 1 := by
    rw [h_loc_6632]
    exact Submodule.sum_mem _ fun a ha => mem_filtration_iff_support.2 (h_monic_17 _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have h_loc_1640 : TaylorCoefficient ∈ weighted_polynomial_subspace p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (extended_triple_weights d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weighted_polynomial_subspace_iff.2 (h_monic_17 _ (· = E) a _ (mem_weighted_polynomial_subspace_iff.1 h_loc_379 a (Finset.mem_filter.1 ha).1))
  have hlt : TaylorCoefficient ∈ weighted_polynomial_submodule_1 p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) extended_triple_weight t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_filtration_iff_support.2 (h_monic_17 _ ((t : ℝ) ≤ ·) a _ (mem_filtration_iff_support.1 h_loc_18107 a (Finset.mem_filter.1 ha).1))
  have hlg : TaylorCoefficient ∈ weight_filtration p (fun _ : Option (Fin 3) => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) augmented_weights_1 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weighted_submodule_iff_support.2 (h_monic_17 _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have hei_109 := polynomial_weight_estimate p n d t R F TaylorCoefficient E lam s M τ hd hF homogeneous_pred h_loc_14898 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_loc_1640, hlt⟩, hlg⟩)
  have h_loc_13721 := polynomial_support_estimate_3 p n d k R F Qh E hd hF h_loc_8860 (Submodule.mem_inf.2 ⟨h_loc_4725, h_loc_23285⟩)
  obtain ⟨h_le_1946, h_loc_12444⟩ := Submodule.mem_inf.1 hei_109
  obtain ⟨level_ne_one, exc_100⟩ := Submodule.mem_inf.1 h_le_1946
  refine ⟨padic_polynomial_substitution p n R F TaylorCoefficient, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 level_ne_one a ha).trans h_loc_8860, exc_100⟩, h_loc_12444⟩, ?_⟩
  have e : padic_polynomial_substitution_1 p n R A - padic_polynomial_substitution p n R F TaylorCoefficient = padic_polynomial_substitution p n R F Qh := by
    rw [← h_le_4957, hsplit, map_add]
    ring
  rw [e]
  exact h_loc_13721

end w_arith.Roth_1
