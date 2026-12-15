module
public import P.ConstantPowerFreeCount_M96904

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace infinite_squarefree_prime_values_of_constant

theorem eval_eq_coeff_zero_of_nat_degree_eq_zero {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem squarefree_of_prime_sq_not_dvd {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end infinite_squarefree_prime_values_of_constant

open infinite_squarefree_prime_values_of_constant in
theorem infinite_squarefree_values_of_constant : infinite_squarefree_prime_values_of_constant := by
  intro f _ exists_weighted_homogeneous_monic_relation hloc
  have hc : Squarefree (f.coeff 0) := by
    refine squarefree_of_prime_sq_not_dvd fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [eval_eq_coeff_zero_of_nat_degree_eq_zero exists_weighted_homogeneous_monic_relation] at ha
  have h_loc_4613 : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, eval_eq_coeff_zero_of_nat_degree_eq_zero exists_weighted_homogeneous_monic_relation, hc, and_true]
  rw [h_loc_4613]
  exact Nat.infinite_setOfPred_prime

end w_arith.FinitePolynomialEstimates
