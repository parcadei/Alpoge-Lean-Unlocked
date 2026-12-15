module
public import P.ExistsAlgClosedValuationExtension_M28047

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

private theorem single_exponent_weight_one (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : RelationTerm fun _ : κ => n)
    (wed_100 : v.1.2 = 0) : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
  simp only [exists_monic_division_degree_bound, wed_100, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem prime_field_specialization : polynomial_measure_condition_6 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : RelationTerm fun _ : κ => n := ⟨(q, 0), hn⟩
  have exists_weighted_homogeneous_monic_relation := single_exponent_weight_one p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [weighted_polynomial_submodule_1, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, exists_weighted_homogeneous_monic_relation]
    · rw [weight_filtration_1, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, exists_weighted_homogeneous_monic_relation]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
