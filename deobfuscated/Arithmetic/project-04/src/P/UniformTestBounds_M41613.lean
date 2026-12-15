module
public import P.LocalValuationCondition_M30898

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def rational_derivation_coordinate_condition (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def coordinate_valuation_condition (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  rationals_and_tuple_mem_valuation_subring O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded_1 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def is_dominant_coordinate (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, coordinate_valuation_condition h O z i

def eval_section_at_point (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def relative_derivation_pair_condition (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ eval_section_at_point z y W = 0 ∧ eval_section_at_point z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def polynomial_direction_condition_1 (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, Alg_102 g z (w l)) ∧ gen w = ⊤

def derivation_valuation_compatibility (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial_1 ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, Alg_102 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def CommonModulusApproximation_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, polynomial_direction_condition_1 g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, Alg_102 h z x)

def exists_simple_residue_equation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), rationals_and_tuple_mem_valuation_subring O z → c ≠ 0 → Bounded_1 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded_1 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def exists_integral_denominator : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → coordinate_valuation_condition h O z i → Alg_102 h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def ideal_growth_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → coordinate_valuation_condition h O z i → Alg_102 h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def homogeneous_test_restricted_valuation_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → rationals_and_tuple_mem_valuation_subring O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, is_dominant_coordinate O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def integrality_of_nonzero_coordinate_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → is_dominant_coordinate O z i → IsDivisorial_1 ℚ n O

def uniform_test_valuation_integrality_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → rational_derivation_coordinate_condition D z → is_dominant_coordinate O z i → ∀ x,
    bombieri_lang_height_hypothesis.log_derivative_valuation_condition O True (z i • D i) x ∧ ∀ j, j ≠ i → bombieri_lang_height_hypothesis.log_derivative_valuation_condition O False (D j) x

def SzpiroConjectureSharp_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → relative_derivation_pair_condition z y W → ∀ b,
    IsIntegral (ring z) b → eval_section_at_point z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def torus_place_compatibility : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → rational_derivation_coordinate_condition D z → is_dominant_coordinate O z i → relative_derivation_pair_condition z y W →
  z i ^ N / eval_section_at_point z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def iterated_derivation_quotient_bounds : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), rational_derivation_coordinate_condition D z →
  relative_derivation_pair_condition z y W → height_polynomial_bound g W →
    Quo_100 (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      Quo_100 (4 * g) (fun o : Option (Fin n) => o.elim y z) (eval_section_at_point z y W.derivative)

def polynomial_expansion_condition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (rational_derivation_coordinate_condition d u → ∀ i x, exists_section_derivative_matrix d (Function.update u i x) = d i x) ∧ (exists_section_derivative_matrix d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, rational_derivation_coordinate_condition D u ∧ ∀ u', exists_section_derivative_matrix d u' = exists_section_derivative_matrix D u' * exists_section_derivative_matrix d u)

variable (G : ℕ → ℕ)

def Sub_100 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), polynomial_direction_condition_1 g z →
  AlgebraicIndependent ℚ z' → (∀ l, Alg_102 g z (z' l)) → polynomial_direction_condition_1 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (Alg_102 h z x → Alg_102 (G h) z' x) ∧ (Alg_102 h z' x → Alg_102 (G h) z x)

def valuation_extension_bound : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), polynomial_direction_condition_1 g z →
  ∃ y W, relative_derivation_pair_condition z y W ∧ height_polynomial_bound (G g) W ∧ Alg_102 (G g) z y

def valuation_integral_condition : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), polynomial_direction_condition_1 g z → rational_derivation_coordinate_condition D z → rationals_and_tuple_mem_valuation_subring O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, Alg_102 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivation_valuation_compatibility g z D O O'

def UniformTestBounds : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), polynomial_direction_condition_1 g z → rational_derivation_coordinate_condition D z → rationals_and_tuple_mem_valuation_subring O z → c ≠ 0 → Alg_102 g z c →
  O.valuation c < 1 → (∀ x ∈ O, Alg_102 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivation_valuation_compatibility g z D O O'

def valuation_integrality_of_absolute_bounds : Prop := bombieri_lang_height_hypothesis.absolute_value_bound_condition_2 → bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure → uniform_test_valuation_integrality_condition
def has_adic_valuation : Prop := CommonModulusApproximation_1 → exists_integral_denominator → ideal_growth_bound → uniform_test_valuation_integrality_condition → SzpiroConjectureSharp_1 → torus_place_compatibility
def integral_matrix_condition_2 : Prop := CommonModulusApproximation_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Sub_100 G'
def valuation_extension_polynomial_height_condition : Prop := CommonModulusApproximation_1 → number_field_arithmetic_condition_7 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Field.absolute_value_condition_37 G →
  valuation_extension_bound G'
def integral_derivation_condition : Prop := CommonModulusApproximation_1 → exists_simple_residue_equation → exists_integral_denominator → ideal_growth_bound → homogeneous_test_restricted_valuation_condition → integrality_of_nonzero_coordinate_1 → torus_place_compatibility →
  iterated_derivation_quotient_bounds → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_extension_bound G → valuation_integral_condition G'
def lang_silverman_bound_of_witt_and_ideal_data : Prop := exists_simple_residue_equation → polynomial_expansion_condition_2 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Sub_100 G → valuation_integral_condition G →
  UniformTestBounds G'

end w_arith.polynomial_submodule_integrality_condition
