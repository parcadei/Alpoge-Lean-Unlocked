import P.NumberFieldCoordinateConditions_M88061
import P.ExistsIterateCloseToConstant_M27564
import P.CompactChartDensityGluing_M35625

noncomputable section

open Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (exists_bounded_radical_certificate Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure weighted_sum_condition (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace weighted_sum_condition
variable (P : weighted_sum_condition K) {R : Subalgebra k K}

def exists_embedding_transcendental_image (i : Fin 5) (φ : TorusCoordinateRealization R) : ℝ := Real.log (exists_bounded_radical_certificate (φ.exi_110 (P.w i)))
def ψ : TorusCoordinateRealization R → ℝ := (P.m : ℝ)⁻¹ • (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1)
def θ : TorusCoordinateRealization R → ℝ := P.exists_embedding_transcendental_image 2 - P.exists_embedding_transcendental_image 3

variable (k) in
def extension_order_bound (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, Dominates_1 k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n),
    ClopenCoordinateChart U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : Tow_100 (TorusCoordinateRealization R), A.boundary_flag_condition U P.ψ ∧ A.bounded_polynomial_representation_1 U P.θ) ∧ U.rational_exponent_condition P.θ ∧
        ∀ ε > (0 : ℝ), U.EffectiveForm_1 ((E : ℝ) • P.ψ - P.exists_embedding_transcendental_image 4 + ε • U.α)

end weighted_sum_condition

def system_solution_condition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : weighted_sum_condition K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.extension_order_bound k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (derivation_height D u) ^ (j * P.m + e * E + 1)

def System.system_admissible (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.DifferentialGenericPoint x → gen x = ⊤ → Q.finite_lattice_configuration (algebraMap K L ∘ x) →
  (Q.filtered_piece_le_homogeneous_image (algebraMap K L ∘ x)).encard ≤ c → ∃ P : weighted_sum_condition K, P.m ∣ Q.hom_congruence_of_trace_nondegenerate c ∧ P.extension_order_bound ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.rooted_direction_relation (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.Num_100 (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def system_extension_property : Prop := ∀ Q : System, Q.EquivariantRadialContraction → Q.system_admissible → Q.DifferentialExactness

end w_arith.PolynomialLinearAlgebra_1.Cone
