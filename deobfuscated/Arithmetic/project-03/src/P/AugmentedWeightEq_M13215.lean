module
public import P.ExtendedTripleWeights_M96165

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def reindex_relation_term_1 (R : ℕ) {n : ℕ} (v : RelationTerm fun _ : Option (Fin 3) => n) : RelationTerm fun _ : level_polynomial_index R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def reindex_relation_term (R : ℕ) {n : ℕ} (v : RelationTerm fun _ : Option (Fin 3) => n) : RelationTerm fun _ : level_polynomial_data R => n :=
  ⟨(Option.elim v.1.1 (level_coordinate R 0) (level_coordinate R), v.1.2), v.2⟩

private theorem weight_rename_of_proportional {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_loc_2562 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : RelationTerm dep → RelationTerm h_loc_2562) (a : Mat_100 dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * exists_monic_division_degree_bound p (f v) = ω v.1.1 * exists_monic_division_degree_bound p v) :
    finrank_adjoin_le_card_of_galois_labels p ω' (Finsupp.mapDomain f a) = finrank_adjoin_le_card_of_galois_labels p ω a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < h_loc_2562 v.1}) (c : ℕ) => c • (ω' i.1.1 * exists_monic_division_degree_bound p (dep := h_loc_2562) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v wed_100 => by rw [hf v wed_100]

private theorem augmented_weight_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (a : Mat_100 fun _ : Option (Fin 3) => n) :
    finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 (a.filter fun v => v.1.1 = none) = finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [support_partial_degree_add]
  suffices h : finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v wed_100 => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
  have h0 : augmented_weights_1 v.1.1 = 0 := by simp [augmented_weights_1, wed_100.2]
  rw [h0, zero_mul, smul_zero]

theorem polynomial_support_estimate_3 : polynomial_atlas_condition_5 := by
  classical
  intro p _ n d k R F Q E hd _ h_loc_8860 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_18451 : ∀ l, augmented_weights_1 l ≤ extended_triple_weights d l := fun l => by
    unfold augmented_weights_1 extended_triple_weights; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ extended_triple_weights d l := fun l => by
    unfold extended_triple_weights; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ extended_triple_weights d l := fun l => by
    unfold extended_triple_weights; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have eval2_smul_of_is_homogeneous : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [eval2_smul_of_is_homogeneous, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h_mem_2379 : finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) a = E := mem_weighted_polynomial_subspace_iff.1 hE a ha
  have h_le_4758 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 a := mem_filtration_iff_support.1 hg a ha
  set integral_projection_criterion := a.filter fun v => v.1.1 = none with h_arg_2408
  set finite_maximal_orbit_subsets := a.filter fun v => ¬ v.1.1 = none with h_arg_6117
  have hsplit : finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) a = finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) integral_projection_criterion + finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) finite_maximal_orbit_subsets := by
    rw [← support_partial_degree_add, h_arg_2408, h_arg_6117, Finsupp.filter_add_filter_not]
  have h_le_8349 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p (extended_triple_weights d) integral_projection_criterion := degree_nonneg_of_effective hw0 integral_projection_criterion
  have h_le_7019 : finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 integral_projection_criterion ≤ k := by
    rw [augmented_weight_eq]
    exact (adjoint_bound_mono h_loc_18451 a).trans (h_mem_2379.trans_le h_loc_8860)
  have h_le_7822 : finrank_adjoin_le_card_of_galois_labels p 1 finite_maximal_orbit_subsets ≤ k := by
    refine (adjoint_bound_mono hw1 finite_maximal_orbit_subsets).trans ?_
    linarith
  rw [padic_polynomial_substitution, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.mapDomain (reindex_relation_term_1 R) integral_projection_criterion) = finrank_adjoin_le_card_of_galois_labels p augmented_weights_1 integral_projection_criterion := by
      refine weight_rename_of_proportional augmented_weights_1 1 (reindex_relation_term_1 R (n := n)) integral_projection_criterion fun v wed_100 => ?_
      rw [h_arg_2408, Finsupp.support_filter, Finset.mem_filter] at wed_100
      have h1 : augmented_weights_1 v.1.1 = 1 := by simp [augmented_weights_1, wed_100.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (reindex_relation_term_1 R) integral_projection_criterion) 1,
      Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun b hb => ?_, mem_iff_support_weight_le.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [exists_weighted_homogeneous_monic_relation, augmented_weight_eq]
      exact h_le_4758
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [exists_weighted_homogeneous_monic_relation]
      exact h_le_7019
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v wed_100 => ?_
      rw [h_arg_2408, Finsupp.support_filter, Finset.mem_filter] at wed_100
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := wed_100.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (reindex_relation_term R) finite_maximal_orbit_subsets) (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) ∈
        weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
      refine mem_iff_support_weight_le.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [weight_rename_of_proportional 1 1 (reindex_relation_term R (n := n)) finite_maximal_orbit_subsets fun v _ => rfl]
      exact h_le_7822
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v wed_100 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at wed_100
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 wed_100.2
    rfl

end w_arith.Roth_1
