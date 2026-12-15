import P.InvariantSiegelFamily_M34407
import P.InjectiveCommutingContraction_M77983

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open MvPolynomial w_arith.V.EffectiveForm_1

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def IsDivisorial_1 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def exists_section_derivative_matrix (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def rationals_and_tuple_mem_valuation_subring {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def log_derivative_valuation_condition (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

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
  IsDivisorial_1 n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, Alg_102 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def exists_simple_residue_equation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), rationals_and_tuple_mem_valuation_subring O z → c ≠ 0 → Bounded_1 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded_1 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def integrality_of_nonzero_coordinate_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → is_dominant_coordinate O z i → IsDivisorial_1 n O

def uniform_test_valuation_integrality_condition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → rational_derivation_coordinate_condition D z → is_dominant_coordinate O z i → ∀ x,
    log_derivative_valuation_condition O True (z i • D i) x ∧ ∀ j, j ≠ i → log_derivative_valuation_condition O False (D j) x

def SzpiroConjectureSharp_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → relative_derivation_pair_condition z y W → ∀ b,
    IsIntegral (ring z) b → eval_section_at_point z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def polynomial_expansion_condition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (rational_derivation_coordinate_condition d u → ∀ i x, exists_section_derivative_matrix d (Function.update u i x) = d i x) ∧ (exists_section_derivative_matrix d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, rational_derivation_coordinate_condition D u ∧ ∀ u', exists_section_derivative_matrix d u' = exists_section_derivative_matrix D u' * exists_section_derivative_matrix d u)

def independent_specialization : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), polynomial_coordinate_family_condition T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises_1 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def coordinate_condition_of_specialization : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises_1 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → polynomial_coordinate_family_condition T ρ x → polynomial_coordinate_family_condition T ρ w

variable (G : ℕ → ℕ)

def adapted_basis_valuation_condition : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | Alg_102 g E.y f}.Finite ∧ {f | Alg_102 g E.y f}.ncard ≤ G g

def Sub_100 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), polynomial_direction_condition_1 g z →
  AlgebraicIndependent ℚ z' → (∀ l, Alg_102 g z (z' l)) → polynomial_direction_condition_1 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (Alg_102 h z x → Alg_102 (G h) z' x) ∧ (Alg_102 h z' x → Alg_102 (G h) z x)

def valuation_extension_bound : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), polynomial_direction_condition_1 g z →
  ∃ y W, relative_derivation_pair_condition z y W ∧ height_polynomial_bound (G g) W ∧ Alg_102 (G g) z y

def UniformTestBounds : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), polynomial_direction_condition_1 g z → rational_derivation_coordinate_condition D z → rationals_and_tuple_mem_valuation_subring O z → c ≠ 0 → Alg_102 g z c →
  O.valuation c < 1 → (∀ x ∈ O, Alg_102 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivation_valuation_compatibility g z D O O'

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
