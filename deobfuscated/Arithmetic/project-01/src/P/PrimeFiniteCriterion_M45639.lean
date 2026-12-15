import P.WittCoefficientSubmoduleMembership_M14404

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem prime_finite_criterion : map_of_equiv_add_smul_one_eq_shift := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* Pol_101 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * exists_universal_support_polynomial p (fun _ : ι => m + 1) S k) =
      WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x + exists_universal_support_polynomial p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end w_arith.FixedDegree_1
