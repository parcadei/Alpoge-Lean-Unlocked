import Mathlib
import P.ArithmeticAction_M22590
import P.CoefficientBoundOfAlgebraicIndependenc_M37629

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

open Polynomial

noncomputable section

instance algebraic_numbers_is_alg_closed_1 : IsAlgClosed Alg_100 :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def complexify_bivariate_polynomial (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def NoetherianSetSystem {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def exists_dvd_of_box_dimension : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def intermediate_field_boundedness : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * complexify_bivariate_polynomial k (Ψ j)

def field_polynomial_extension_condition : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ complex_polynomial_relation N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial Alg_100)),
        LinearIndependent Alg_100 b → Φ = ∑ j, C (C (b j)) * complexify_bivariate_polynomial Alg_100 (Ψ j) →
          ∀ x y : ℂ, complex_polynomial_relation N x y ↔ ∀ j, evalEval x y (complexify_bivariate_polynomial Alg_100 (Ψ j)) = 0

def vanishing_of_many_curve_points_2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial Alg_100)),
    ∀ x y : ℂ, complex_polynomial_relation N x y ↔ ∀ j, evalEval x y (complexify_bivariate_polynomial Alg_100 (Ψ j)) = 0

def intermediate_polynomial_condition_46 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), complex_polynomial_relation N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def exists_small_kernel_vector_3 : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (NoetherianSetSystem t) x → IsAlgebraic (NoetherianSetSystem t) y →
      (minpoly (NoetherianSetSystem t) x).natDegree ≤ m → (minpoly (NoetherianSetSystem t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : Alg_100), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) Alg_100,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def intermediate_field_evaluation_condition : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (NoetherianSetSystem t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def small_kernel_condition : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def algebraic_fixed_point_descent : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def period_function_space : Prop := small_kernel_condition ∧ algebraic_fixed_point_descent

def algebraic_polynomial_condition_1 : Prop := exists_dvd_of_box_dimension ∧ intermediate_field_boundedness ∧ field_polynomial_extension_condition ∧ intermediate_polynomial_condition_46 ∧ exists_small_kernel_vector_3 ∧ period_function_space

theorem eval_complexify_bivariate (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (complexify_bivariate_polynomial k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold complexify_bivariate_polynomial
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem eval_complexify_bivariate_sum (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * complexify_bivariate_polynomial k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * complexify_bivariate_polynomial k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, eval_complexify_bivariate,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem curve_vanishing_of_field_bound (blo_104 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (hD : intermediate_field_boundedness) (hC : field_polynomial_extension_condition) : vanishing_of_many_curve_points_2 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := blo_104 N hN
  obtain ⟨q, b, Ψ, hb, h_mem_1416⟩ := hD Alg_100 Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb h_mem_1416⟩

theorem algebraic_of_modular_relation (h : intermediate_polynomial_condition_46) (N : ℕ) (x y : ℂ) (hxy : complex_polynomial_relation N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem minpoly_condition_of_small_kernel (h : exists_small_kernel_vector_3) : intermediate_field_evaluation_condition := by
  intro r t ht m x hx exists_weighted_homogeneous_monic_relation
  have halg : IsAlgebraic (NoetherianSetSystem t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (NoetherianSetSystem t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg exists_weighted_homogeneous_monic_relation exists_weighted_homogeneous_monic_relation 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : Alg_100)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end EllipticFunctionArithmetic.C
