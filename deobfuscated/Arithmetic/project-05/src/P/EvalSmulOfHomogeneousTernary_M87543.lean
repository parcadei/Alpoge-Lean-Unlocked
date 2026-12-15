import P.PolynomialDependencyCondition_M08075

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem HomogeneousBinaryMap.derivation_smul_constant (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [HomogeneousBinaryMap.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_of_homogeneous_ternary (f.homogeneous e) a x

private theorem HomogeneousBinaryMap.iterate_lift_smul (f : HomogeneousBinaryMap F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.derivation_smul_constant, ← pow_mul, pow_succ]

private theorem comparison_smul_smul (b c : F) (u v : Fin 2 → F) :
    derivation_expansion_comparison (b • u) (c • v) = b * c * derivation_expansion_comparison u v := by
  simp only [derivation_expansion_comparison, Pi.smul_apply, smul_eq_mul]
  ring

theorem finite_coordinate_field_criterion : polynomial_dependency_condition := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, derivation_expansion_comparison (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      derivation_expansion_comparison (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.iterate_lift_smul, f.iterate_lift_smul, comparison_smul_smul]
    simp [ha]
  simp only [HomogeneousBinaryMap.projective_iterates_proportional, key, smul_ne_zero_iff_right ha]
end w_arith.uniform_boundedness_of_preperiodic_points
