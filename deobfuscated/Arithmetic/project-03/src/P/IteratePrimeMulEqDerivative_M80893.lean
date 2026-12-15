module
public import P.DyadicScaleBounds_M53251
public import P.ExistsNsmulMemLatticeSpan_M19226

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102.Pri_101.PolynomialElimination_2.PolynomialIndependence_3

section projective_valuation_criterion
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem iterate_prime_mul_eq_derivative {p : ℕ} {c : A}
    (h_mem_894 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h_mem_894, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem linear_independent_polynomial_iterates (h : IndicatorDecomposition T) {c : A} (hc : c ≠ 0)
    (h_mem_894 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_linIndep_45
  obtain ⟨m, hm, wed_100⟩ := exists_mem_saturation_of_dependent (fun i => T^[i] f) h_linIndep_45
  refine absurd (card_le_of_independent_mem_saturated_span (v := fun i : Fin m => T^[i] f) (linear_independent_iterate_derivative hf hp) fun i => ?_)
    (not_le.2 hm)
  refine mem_saturation_of_smul_mem (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← iterate_prime_mul_eq_derivative h_mem_894]
  exact iterate_mem_saturated_span T h.smul wed_100 _

theorem iterate_coefficient_matrix_nonsingular (h : IndicatorDecomposition T) {c : A} (hc : c ≠ 0)
    (h_mem_894 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_le_8841⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (linear_independent_polynomial_iterates h hc h_mem_894 hf hp) g ?_))
  rw [linear_combination_eq_sum_monomials fun i => h.nat_degree_iterate_le f i, h_le_8841]
  simp

end projective_valuation_criterion

section derivation_triple
variable (p : ℕ) [Fact p.Prime]

theorem auxiliary_transform_constant (b : ℕ) (q : local_pair_relation p) : auxiliary_polynomial_transform_3 p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [auxiliary_polynomial_transform_3, Polynomial.sum_C_index]

theorem auxiliary_transform_variable (b : ℕ) :
    auxiliary_polynomial_transform_3 p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : preserves_product_and_polynomial p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [auxiliary_polynomial_transform_3, Polynomial.sum_X_index]

def auxiliary_derivation (h_arg_6422 : polynomial_elimination_hypothesis_3) (b : ℕ) : auxiliary_coefficient_polynomial p →+ auxiliary_coefficient_polynomial p :=
  AddMonoidHom.mk' (auxiliary_polynomial_transform_3 p b) fun f g => (h_arg_6422 p 0 b 0 f g).2.2.2

theorem auxiliary_derivation_leibniz (h_arg_6422 : polynomial_elimination_hypothesis_3) (b : ℕ) : IndicatorDecomposition (auxiliary_derivation p h_arg_6422 b) where
  mul f g := by
    change auxiliary_polynomial_transform_3 p b (f * g) = f * auxiliary_polynomial_transform_3 p b g + g * auxiliary_polynomial_transform_3 p b f
    rw [(h_arg_6422 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, auxiliary_transform_constant p b q⟩
  var := ⟨_, auxiliary_transform_variable p b⟩

end derivation_triple

theorem prime_bound_of_specialization (h_arg_13771 : prime_iterate_derivative_identity) (h_arg_6422 : polynomial_elimination_hypothesis_3) : polynomial_multiplicity_condition_1 := by
  intro p _ b T Q analytic_polynomial_condition_of_special_linear polynomial_estimate_of_embedding_weights hQ hT h_mem_894
  subst hT
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial p) (local_pair_relation p)).injective p
  have hb : (b : preserves_product_and_polynomial p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (preserves_product_and_polynomial p) p]
    exact fun h => absurd (Nat.le_of_dvd analytic_polynomial_condition_of_special_linear h) (not_le.2 polynomial_estimate_of_embedding_weights)
  have hc : (MvPolynomial.C (b : preserves_product_and_polynomial p) * MvPolynomial.X 1 ^ p : local_pair_relation p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact iterate_coefficient_matrix_nonsingular (auxiliary_derivation_leibniz p h_arg_6422 b) hc (h_arg_13771 p b) hQ h_mem_894

end w_arith.Roth_1.NaturalScalarFamilyCondition
