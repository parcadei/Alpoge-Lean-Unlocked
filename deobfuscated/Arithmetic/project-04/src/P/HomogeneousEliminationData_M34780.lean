module
public import P.MemWeightFiltrationMono_M01690
public import P.EvalReindexRelationTerms_M90144

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrix_triple (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def valuation_comparison_of_linear_forms (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem matrix_triple_mul_inverse (A : Type) [CommRing A] (v : Fin 3) : matrix_triple A v * valuation_comparison_of_linear_forms A v = 1 := by
  fin_cases v
  · simp [matrix_triple, valuation_comparison_of_linear_forms]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_triple, valuation_comparison_of_linear_forms]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_triple, valuation_comparison_of_linear_forms]

theorem matrix_triple_action_pair {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    MultivariatePolynomial_2.arithmeticAction_1 (matrix_triple (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [matrix_triple, MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem matrix_triple_action_witt_lift {S : Type} [CommRing S] [Algebra K S] (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    WittCoordinateLift.map φ (joint_or_coordinate_function p K m v e) = MultivariatePolynomial_2.arithmeticAction_1 (matrix_triple (WittVector p K) v)
      ![WittCoordinateLift.map φ (exists_universal_support_polynomial p _ K) 1 ^ e * WittCoordinateLift.map φ (exists_universal_support_polynomial p _ K) 2, WittCoordinateLift.map φ (exists_universal_support_polynomial p _ K) 0] := by
  rw [matrix_triple_action_pair]
  funext i
  fin_cases v <;> fin_cases i <;> simp [joint_or_coordinate_function, sig, WittCoordinateLift.map]

variable (K m) in
def coefficient_property_of_finite_expansion : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] (Pol_101 K (exponent_vector 3 (m + 1)))[X] :=
  aeval fun v => if v = relation_term_value m then Polynomial.X else Polynomial.C (X v)

theorem eval_coefficient_expansion (Q : Pol_101 K (exponent_vector 3 (m + 1))) : (coefficient_property_of_finite_expansion K m Q).eval (X (relation_term_value m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [coefficient_property_of_finite_expansion]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, coefficient_property_of_finite_expansion, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem power_le_support_exponent {Q : Pol_101 K (exponent_vector 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ coefficient_property_of_finite_expansion K m Q)
    {a : Mat_100 (exponent_vector 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (relation_term_value m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (relation_term_value m) ^ M * R.eval (X (relation_term_value m)) := by
    rw [← eval_coefficient_expansion Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (relation_term_value m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev HomogeneousEliminationData : Type := FractionRing (Pol_101 K (exponent_vector 3 (m + 1)))

variable (K m) in
def homogeneous_elimination_map : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] (HomogeneousEliminationData K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (Pol_101 K (exponent_vector 3 (m + 1))) (HomogeneousEliminationData K m))).comp (coefficient_property_of_finite_expansion K m)

theorem elimination_polynomial_eq_map (Q : Pol_101 K (exponent_vector 3 (m + 1))) : homogeneous_elimination_map K m Q = (coefficient_property_of_finite_expansion K m Q).map (algebraMap _ (HomogeneousEliminationData K m)) := rfl

theorem support_exponent_ge {Q : Pol_101 K (exponent_vector 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ homogeneous_elimination_map K m Q)
    {a : Mat_100 (exponent_vector 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (relation_term_value m) := by
  refine power_le_support_exponent ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (HomogeneousEliminationData K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem constant_coeff_eq_variable_image {S : Type} [CommRing S] (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* S) (l : Fin 3) :
    (WittCoordinateLift.map φ (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittCoordinateLift.map, WittVector.map_coeff, exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem univariate_projection_variable : homogeneous_elimination_map K m (X (relation_term_value m)) = Polynomial.X := by
  rw [elimination_polynomial_eq_map, coefficient_property_of_finite_expansion, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem eval_zero_ne_zero_of_ne_distinguished {v : RelationTerm (exponent_vector 3 (m + 1))} (wed_100 : v ≠ relation_term_value m) : (homogeneous_elimination_map K m (X v)).eval 0 ≠ 0 := by
  rw [elimination_polynomial_eq_map, coefficient_property_of_finite_expansion, aeval_X, ite_eq_right wed_100, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem ternary_coeff_of_prime_not_dvd [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : Pol_101 K (exponent_vector 2 (m + 1))}
    (hP : MultivariatePolynomial_2.WittAuxiliaryPolynomial (matrix_triple (WittVector p K)) m μ₁ μ₂ T (rename (fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : Mat_100 (exponent_vector 2 (m + 1))) {a : Mat_100 (exponent_vector 3 (m + 1))}
    (ha : a ∈ (ev K _ (joint_or_coordinate_function p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (relation_term_value m) := by
  have : Infinite (HomogeneousEliminationData K m) := Infinite.of_injective _ (algebraMap K (HomogeneousEliminationData K m)).injective
  refine support_exponent_ge ?_ ha
  have eva_108 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm (exponent_vector 3 (m + 1))) ≠ relation_term_value m :=
    fun l hl h => hl (congrArg (fun w : RelationTerm (exponent_vector 3 (m + 1)) => w.1.1) h)
  rw [map_coordinate_eval, matrix_triple_action_witt_lift]
  refine inverse_matrix_substitution_1 hP v (matrix_triple_mul_inverse _ v) he ?_ ?_ ?_ I
  · rw [constant_coeff_eq_variable_image]; exact univariate_projection_variable
  · rw [constant_coeff_eq_variable_image]; exact eval_zero_ne_zero_of_ne_distinguished (eva_108 2 (by decide))
  · rw [constant_coeff_eq_variable_image]; exact eval_zero_ne_zero_of_ne_distinguished (eva_108 0 (by decide))

theorem weight_eq_head_add_sum {d : ℕ} (I : Mat_100 (exponent_vector d (m + 1))) : finrank_adjoin_le_card_of_galois_labels p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, wt, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem weighted_exponent_sum {d : ℕ} (i : Fin d) (a : Mat_100 (exponent_vector d (m + 1))) :
    finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {i}) a =
      (Finsupp.weight (MultivariatePolynomial_2.coordinate_order p i) (a.mapDomain fun v : RelationTerm (exponent_vector d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, MultivariatePolynomial_2.coordinate_order, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, MultivariatePolynomial_2.coordinate_order, h]

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdentities_1
