import P.ExistsCommonHomogeneousDenominator_M02339
import P.ExistsSectionDerivativeMatrix_M78652

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

structure CharZeroCoordinateData (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : rational_derivation_coordinate_condition D (y ∘ T)

attribute [instance] CharZeroCoordinateData.field CharZeroCoordinateData.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def ArithmeticChartSizeBound (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, rationals_and_tuple_mem_valuation_subring O z ∧
  (∀ i, Alg_102 s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def dominant_after_coordinate_inversion (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := is_dominant_coordinate O (Function.update τ l (τ l)⁻¹) l

abbrev is_unit_of_specialized_block_matrix {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace CharZeroCoordinateData
variable {d : ℕ} (X : CharZeroCoordinateData d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def Inv_100 (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, Alg_102 s X.τ (e i)
def Num_100 (O : ValuationSubring X.K) : Prop := rationals_and_tuple_mem_valuation_subring O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (derivation_height X.D u) ^ m
def valuation_subring_derivation_condition (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial_1 X.n O → ∃ u, X.Le O m f u
def IsForm_1 (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial_1 X.n O → ∃ u, (X.Num_100 O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def local_function_bound_2 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * derivation_height X.D u))
def uniform_extension_property (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.valuation_subring_derivation_condition m (X.y a ^ j * f)) ∧ ∀ O, X.Num_100 O → X.local_function_bound_2 O L m f
def valuation_subrings_agree_at (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ArithmeticChartSizeBound s X.τ O ∧ Alg_102 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end CharZeroCoordinateData

def valuation_integrality_condition_15 : Prop := ∀ (d : ℕ) (X : CharZeroCoordinateData d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → rationals_and_tuple_mem_valuation_subring O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial_1 X.n O ∧ ∀ u, aeval X.τ q * derivation_height X.D u ∈ O) ∧
  ∀ l, dominant_after_coordinate_inversion X.τ l O → IsDivisorial_1 X.n O ∧ ∀ u, derivation_height X.D u ∈ O

def exists_subtuple_with_unit_polynomial_values : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → rational_derivation_coordinate_condition D u → rationals_and_tuple_mem_valuation_subring O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def rational_prime_weight_bound : Prop := ∀ (d : ℕ) (X : CharZeroCoordinateData d) (O : ValuationSubring X.K) (π : X.K), IsDivisorial_1 X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * derivation_height X.D u) u₀

def DerivationEmbeddingFamily : Prop := ∀ (d L m j : ℕ) (X : CharZeroCoordinateData d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.uniform_extension_property L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.IsForm_1 (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def valuation_integral_extension : Prop := ∀ (g d : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded_1 (G g) H ∧ ∀ O : ValuationSubring X.K, rationals_and_tuple_mem_valuation_subring O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.Num_100 O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def number_field_extension_condition : Prop := ∀ (g d : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded_1 (G g) H ∧ ∀ m f, X.IsForm_1 m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def valuation_integral_reduction : Prop := ∀ (g d : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.Inv_100 (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, dominant_after_coordinate_inversion X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ is_unit_of_specialized_block_matrix e

def integral_valuation_condition_8 : Prop := ∀ (g d m : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.Inv_100 (G g) e ∧ ∀ f, X.IsForm_1 m f → f ∈ is_unit_of_specialized_block_matrix e

def integral_extension_condition_16 : Prop := ∀ (s d m N : ℕ) (X : CharZeroCoordinateData d) (e : Fin N → X.K), X.Inv_100 s X.y → X.Inv_100 s e → m ≤ s →
  ∀ f ∈ is_unit_of_specialized_block_matrix e, X.valuation_subring_derivation_condition m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.Inv_100 (G s) u ∧ X.Le O m f u

def valuation_integral_comparison : Prop := ∀ (s d N : ℕ) (X : CharZeroCoordinateData d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.Inv_100 s X.y → X.Inv_100 s w → (∀ i, X.τ i ∈ gen w) → rationals_and_tuple_mem_valuation_subring O w → φ ∉ O → ∃ O', ArithmeticChartSizeBound (G s) X.τ O' ∧ rationals_and_tuple_mem_valuation_subring O' w ∧ φ ∉ O'

def CutOutInWeight_1 : Prop := ∀ (s d N : ℕ) (X : CharZeroCoordinateData d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.Inv_100 s X.y → X.Inv_100 s φ →
  ArithmeticChartSizeBound s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def integral_reduction_condition : Prop := ∀ (s d m N : ℕ) (X : CharZeroCoordinateData d) (e : Fin N → X.K) (b : X.K), X.Inv_100 s X.y → X.Inv_100 s e → m ≤ s →
  ¬ X.valuation_subring_derivation_condition m b → X.valuation_subrings_agree_at (G s) b {f | f ∈ is_unit_of_specialized_block_matrix e ∧ X.valuation_subring_derivation_condition m f}

def degree_height_condition : Prop := ∀ (s d m : ℕ) (X : CharZeroCoordinateData d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.Inv_100 s X.y →
  m ≤ s → Alg_102 s X.τ b → X.Num_100 O → X.Inv_100 s u → (∀ i, O.valuation (u i) = 1) → derivation_height X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.Inv_100 (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (derivation_height X.D u) < O.valuation (derivation_height X.D u')) ∨ X.valuation_subrings_agree_at (G s) b {f | X.IsForm_1 m f}

def integral_lifting_condition : Prop := ∀ (s d L m : ℕ) (X : CharZeroCoordinateData d) (b : X.K) (O : ValuationSubring X.K), X.Inv_100 s X.y → 0 < L →
  L ≤ s → m ≤ s → Alg_102 s X.τ b → X.Num_100 O → X.local_function_bound_2 O L m b ∨ X.valuation_subrings_agree_at (G s) b {f | X.IsForm_1 m f}

def SiegelGeneratorStep : Prop := ∀ (s d L m j N : ℕ) (X : CharZeroCoordinateData d) (e : Fin (N + 1) → X.K), X.Inv_100 s X.y → X.Inv_100 s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.uniform_extension_property L m j (e l)) → ∃ e' : Fin N → X.K, X.Inv_100 (G s) e' ∧ (∀ i, e' i ∈ is_unit_of_specialized_block_matrix e) ∧
    ∀ f ∈ is_unit_of_specialized_block_matrix e, (∀ a, X.IsForm_1 m (X.y a ^ j * f)) → f ∈ is_unit_of_specialized_block_matrix e'

def weighted_polynomial_condition : Prop := ∀ (s d L m j N : ℕ) (X : CharZeroCoordinateData d) (e : Fin N → X.K), X.Inv_100 s X.y → X.Inv_100 s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ is_unit_of_specialized_block_matrix e, f ≠ 0 → (∀ a, X.IsForm_1 m (X.y a ^ j * f)) →
    ∃ b ∈ is_unit_of_specialized_block_matrix e, b ≠ 0 ∧ Alg_102 (G s) X.τ b ∧ X.uniform_extension_property L m j b

def exists_common_form_multiplier : Prop := ∀ (g d : ℕ) (X : CharZeroCoordinateData d), X.Inv_100 g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ Alg_102 (G g) X.τ f ∧ ∀ a, X.IsForm_1 m (X.y a ^ j * f)

def integral_valuation_condition_5 : Prop := integrality_of_nonzero_coordinate_1 → uniform_test_valuation_integrality_condition → polynomial_expansion_condition_2 → valuation_integrality_condition_15
def integral_valuation_extension_6 : Prop := exists_simple_residue_equation → exists_subtuple_with_unit_polynomial_values
def integral_valuation_restriction : Prop := uniform_test_valuation_integrality_condition → FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → rational_prime_weight_bound
def integral_valuation_comparison : Prop := rational_prime_weight_bound → DerivationEmbeddingFamily
def integral_valuation_locality : Prop := SzpiroConjectureSharp_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_extension_bound G → valuation_integral_extension G'
def extension_condition_of_finite_place_and_integral : Prop := FieldExtensionData.valuation_unit_ratio_representation → valuation_integrality_condition_15 → ∀ G, valuation_integral_extension G → number_field_extension_condition G
def integral_valuation_condition_16 : Prop := FieldExtensionData.valuation_unit_ratio_representation → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_extension_bound G → valuation_integral_reduction G'
def integral_valuation_descent : Prop := valuation_integrality_condition_15 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_extension_condition G → valuation_integral_reduction G → integral_valuation_condition_8 G'
def integral_valuation_lifting : Prop := FieldExtensionData.valuation_unit_ratio_representation → ∀ G, Pol_100.siegel_family_integral_extension_condition G → valuation_integral_comparison G
def cut_out_in_weight_of_norm_mean : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → CutOutInWeight_1 G'
def integral_valuation_specialization : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → integral_extension_condition_16 G → valuation_integral_comparison G → integral_reduction_condition G'
def valuation_integrality_condition_6 : Prop := polynomial_expansion_condition_2 → exists_subtuple_with_unit_polynomial_values → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Sub_100 G → UniformTestBounds G → degree_height_condition G'
def integral_valuation_extension : Prop := ∀ G G', theta_locus_at 1 G G' → degree_height_condition G → integral_lifting_condition G'
def cone_tangent_specialization_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → CutOutInWeight_1 G → integral_reduction_condition G → integral_lifting_condition G → SiegelGeneratorStep G'
def size_hypothesis : Prop := ∀ G G', theta_locus_at 1 G G' → SiegelGeneratorStep G → weighted_polynomial_condition G'
def integral_valuation_finiteness : Prop := weighted_power_valuation_bound → DerivationEmbeddingFamily → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → integral_valuation_condition_8 G → weighted_polynomial_condition G → exists_common_form_multiplier G'

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
