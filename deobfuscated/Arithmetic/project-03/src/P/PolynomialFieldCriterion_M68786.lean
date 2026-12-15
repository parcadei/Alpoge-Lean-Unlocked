module
public import P.IndexedCoefficients_M50044

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem polynomial_field_criterion_3 : polynomial_height_estimate_4 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [power_vector, indexed_coefficients, map_pow, zsmul_eq_mul, mul_comm]

end w_arith.Roth_1.Subspace_1
