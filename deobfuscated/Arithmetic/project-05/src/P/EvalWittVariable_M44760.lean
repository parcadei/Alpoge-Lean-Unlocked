module
public import P.PoleBoundData_M70210

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

private theorem eval_witt_variable_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : WittCoordinateLift p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [disjoint_average_norm_dist_bounds, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem coeff_zero_ne_zero_of_prod_eq_int {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ}
    {a : Fin d → WittVector p K} {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N)
    (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

theorem number_field_prime_condition_36 : witt_eval_ne_zero_of_norm_not_dvd_by_prime := by
  intro F _ _ p _ d r m σ z e hσ hp
  have hc := coeff_zero_ne_zero_of_prod_eq_int (hσ (z SevenIndexConstraint.auxiliary_variable_polynomial_transform)) hp
  simp only [map_prod, map_pow, eval_witt_variable_2]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pow_ne_zero _ (hc i))

end w_arith.ridout_form_condition
