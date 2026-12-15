module
public import P.IntegralDifferentialBasis_M66931

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition
open Fintype (card)

structure QuotientComplexityBound (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, Alg_102 g z (w l)) →
    Quo_100 g w x → Alg_102 (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, Alg_102 g z (y l)) →
    Alg_102 g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → Alg_102 (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, Alg_102 g z (M i j)) → Alg_102 (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, Alg_102 g z (D (z i))) → Alg_102 g z x →
    Alg_102 (G g) z (D x)

structure SublatticeShiftAndTailConditions (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  scaled_span_pow_mul_mem : ∀ b, (a + b + 2) ^ 4 ≤ G b
  alg_size_arithmetic : Pol_100.integral_subfield_condition_1 G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    QuotientComplexityBound a G z
  root : Lang_1.specialized_root_height_bound G
  height : quot_of_size_height_bound G

def SiegelGeneratorStep (a : ℕ) (G G' : ℕ → ℕ) : Prop := SublatticeShiftAndTailConditions a G ∧ ∀ b, G^[99] b ≤ G' b

def tuple_complexity_condition (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, Alg_102 g z (w l)) ∧ gen w = ⊤

def admissible_pair_indices (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def IntegralProjectiveFamily {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def tuple_scalar_condition (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, Alg_102 s (fun j : Set.Iio i => t j) (α i)

def adapted_basis_valuation_condition : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | Alg_102 g y f}.Finite ∧ {f | Alg_102 g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def is_integral_at_valuation : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → rational_derivation_coordinate_condition D t →
  tuple_scalar_condition s t α → FieldExtensionData.der_117 D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, Bounded_1 (s * s + s) (p i)) ∧
      O.valuation (FieldExtensionData.der_117 D (t - α)) ≤ O.valuation (FieldExtensionData.der_117 D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def Sub_100 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), tuple_complexity_condition a g z →
  AlgebraicIndependent ℚ z' → (∀ l, Alg_102 g z (z' l)) → tuple_complexity_condition a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (Alg_102 h z x → Alg_102 (G h) z' x) ∧ (Alg_102 h z' x → Alg_102 (G h) z x)

def valuation_extension_bound : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), tuple_complexity_condition a g z →
  ∃ y W, relative_derivation_pair_condition z y W ∧ height_polynomial_bound (G g) W ∧ Alg_102 (G g) z y

def valuation_integral_condition : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), tuple_complexity_condition a g z → rational_derivation_coordinate_condition D z → rationals_and_tuple_mem_valuation_subring O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, Alg_102 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivation_valuation_compatibility g z D O O'

def UniformTestBounds : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), tuple_complexity_condition a g z → rational_derivation_coordinate_condition D z → rationals_and_tuple_mem_valuation_subring O z → c ≠ 0 → Alg_102 g z c →
  O.valuation c < 1 → (∀ x ∈ O, Alg_102 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivation_valuation_compatibility g z D O O'

def number_field_valuation_hypothesis_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), admissible_pair_indices a P T → bounded_parameter_specialization g P T e t b → rationals_and_tuple_mem_valuation_subring O t →
  IntegralDifferentialBasis g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.der_117 u ^ e) ∨
    ∃ u', IntegralDifferentialBasis (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.der_117 u) < O.valuation (P.der_117 u')

def bombieri_lang_conjecture_3 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → IntegralProjectiveFamily O {x | Quo_100 (G g) (t ∘ e) x} ξ R →
    ∃ R', IntegralProjectiveFamily O {x | Alg_102 g (t ∘ e) x} ξ R'

def exists_algebraic_shift_for_valuation_subalgebra : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  IntegralProjectiveFamily O {x | Alg_102 (G g) (c ∘ some) x} ξ R → ∃ α R', Alg_102 (G g) (c ∘ some) α ∧
    IntegralProjectiveFamily O {x | Quo_100 g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def valuation_integrality_condition_3 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, tuple_scalar_condition (G g) t α ∧ IntegralProjectiveFamily O {x | Alg_102 g t x} (t - α) R

def jacobian_coordinate_condition (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  height_index_condition g P T ∧ GeometricAuxiliaryHypotheses.admissible_multi_index P T ∧ e ≤ g ∧ (∀ j, Alg_102 g (P.x ∘ T) (t j)) ∧
    (∀ i, Alg_102 g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, IsDivisorial_1 ℚ P.n O →
      rationals_and_tuple_mem_valuation_subring O t → ∃ u i, 1 ≤ O.valuation (b i * P.der_117 u ^ e)

def integral_valuation_condition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), admissible_pair_indices a P T → jacobian_coordinate_condition g P T e t b → ∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O t →
    ∃ u i, IntegralDifferentialBasis (G g) P T u ∧ 1 ≤ O.valuation (b i * P.der_117 u ^ e)

def integral_matrix_condition_2 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → Sub_100 a G'
def valuation_extension_polynomial_height_condition : Prop := ∀ a G G', SiegelGeneratorStep a G G' → valuation_extension_bound a G'
def integral_derivation_condition : Prop := exists_simple_residue_equation → exists_integral_denominator → ideal_growth_bound → homogeneous_test_restricted_valuation_condition → integrality_of_nonzero_coordinate_1 → torus_place_compatibility →
  iterated_derivation_quotient_bounds → ∀ a G G', SiegelGeneratorStep a G G' → valuation_extension_bound a G → valuation_integral_condition a G'
def lang_silverman_bound_of_witt_and_ideal_data : Prop := exists_simple_residue_equation → polynomial_expansion_condition_2 → ∀ a G G', SiegelGeneratorStep a G G' → Sub_100 a G → valuation_integral_condition a G → UniformTestBounds a G'
def valuation_bound_lift : Prop := polynomial_expansion_condition_2 → ∀ a G G', SiegelGeneratorStep a G G' → Sub_100 a G → UniformTestBounds a G → number_field_valuation_hypothesis_4 a G'
def valuation_extension_reduction_1 : Prop := (log_derivative_unit_det_criterion.rational_subalgebra_criterion fun _ _ _ _ => True) → adapted_basis_valuation_condition → ∀ a G G', SiegelGeneratorStep a G G' →
  bombieri_lang_conjecture_3 a G'
def local_valuation_of_lift_and_global_bounds : Prop := adapted_basis_valuation_condition → ∀ a G G', SiegelGeneratorStep a G G' → exists_algebraic_shift_for_valuation_subalgebra G'
def integral_closure_condition_3 : Prop := ∀ a G G', SublatticeShiftAndTailConditions a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → bombieri_lang_conjecture_3 a G → exists_algebraic_shift_for_valuation_subalgebra G →
  valuation_integrality_condition_3 a G'
def valuation_ring_integrality_condition : Prop := bombieri_lang_height_hypothesis.derivation_extends_to_algebraic_closure → polynomial_expansion_condition_2 → ArithmeticValuations.global_height_condition_5 → is_integral_at_valuation → ∀ a G G', SiegelGeneratorStep a G G' →
  valuation_integrality_condition_3 a G → integral_valuation_condition a G'

end w_arith.LogarithmicHeights_1
