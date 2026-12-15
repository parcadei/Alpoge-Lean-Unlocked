import P.FiniteRelationWitnesses_M99403
import P.UniformArithmeticBounds_M71333

noncomputable section

open NumberField Module

namespace SmoothHypersurfaces_1.EffectiveForm_1

def log_height_le_adelic_height_with_error : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  AuxiliaryPolynomialBounds b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  AuxiliaryPolynomialBounds b y (fun j => exi_138 ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (tendsto_of_flat_valuation_transfer τ) ≤ m * w_arith.V.adelic_height J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure ValuationChartHypotheses : Prop where
  HeightOnePrimes : ideal_arithmetic_condition_1 → log_height_le_adelic_height_with_error
  OptionIndexEmbedding : primrec_computable_arithmetic_closure → dedekind_arithmetic_condition_11 → specialized_root_height_bound → log_height_le_adelic_height_with_error → w_arith.FieldPointFunctor.dual_number_arithmetic_polynomial_condition → primitive_recursive_relation_height_bound

end SmoothHypersurfaces_1.EffectiveForm_1
