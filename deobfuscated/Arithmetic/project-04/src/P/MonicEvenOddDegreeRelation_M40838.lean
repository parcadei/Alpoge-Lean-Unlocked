module
public import P.WeierstrassCoordinateLaws_M81398

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem monic_even_odd_degree_relation {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (h_arg_13753 : F₁.natDegree = 2 * n₁ + 1) (h_loc_9427 : E₁.Monic)
    (h_arg_2593 : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (h_arg_11866 : F₂.natDegree = 2 * n₂ + 1)
    (h_loc_11752 : E₂.Monic) (h_arg_14701 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (com_102 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (h_loc_11752.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (h_loc_9427.pow e)
  have h_loc_13041 : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (h_loc_11752.pow e), natDegree_pow, natDegree_pow, h_arg_13753, h_arg_14701]
    ring
  have h_loc_7783 : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (h_loc_9427.pow e), natDegree_pow, natDegree_pow, h_arg_11866, h_arg_2593]
    ring
  have local_valuation_transfer_of_variable_family : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using com_102 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (h_loc_13041 ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (h_loc_7783 ▸ hS))
  refine ⟨?_, local_valuation_transfer_of_variable_family⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, local_valuation_transfer_of_variable_family]
  rw [coeff_C_mul, coeff_C_mul, ← h_loc_13041, hP.coeff_natDegree, h_loc_13041, ← h_loc_7783, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end Corollaries_1.SubspaceDegree
