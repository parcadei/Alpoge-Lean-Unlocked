module
public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem support_polynomial_constant_coeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    polynomial_coordinate_endomorphism p K ι d n c ((exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (exists_universal_support_polynomial p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [exists_universal_support_polynomial]
    simp [h0]
  · have hX : (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : RelationTerm fun _ : ι × Fin d => n) := by
      simp [exists_universal_support_polynomial, hn]
      try rfl
    rw [hX, polynomial_coordinate_endomorphism, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem prime_finite_type_condition_1 : arithmetic_polynomial_degree_condition_1 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, disjoint_average_norm_dist_bounds p (fun _ : ι × Fin d => n) K (X m) =
      (exists_universal_support_polynomial p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [disjoint_average_norm_dist_bounds, aeval_X]
  rw [hb, map_pow, support_polynomial_constant_coeff, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, disjoint_average_norm_dist_bounds, aeval_C, algebraMap_eq, map_pow]

end w_arith
