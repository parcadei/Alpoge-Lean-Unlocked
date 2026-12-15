module
public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private noncomputable def map_linear_coefficients {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma coeff_linear_image {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (map_linear_coefficients f R).coeff m = f (R.coeff m) := by
  classical
  rw [map_linear_coefficients, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma eval_linear_image {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (map_linear_coefficients f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [map_linear_coefficients, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem proof_of_multivariate_polynomial_condition : mv_polynomial_ext_of_eval_on_infinite_field := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : map_linear_coefficients f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [eval_linear_image, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [coeff_linear_image] using congrArg (fun R => R.coeff m) hf

end w_arith.AbelianHeights_1.valuation_level_condition
