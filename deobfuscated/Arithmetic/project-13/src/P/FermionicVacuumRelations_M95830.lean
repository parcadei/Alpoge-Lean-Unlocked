import P.FieldRangeLeOfRatiosGenerate_M19092
import P.WeightedResidueSubobject_M74154

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition NumberField
open w_arith.E (ThresholdIndexedPath FiniteScaleParameters ContainsSpecialLinear_1 mem_sup_multiples_iff modular_index_bound)

variable {A : MaskedCoefficientBounds} {n : ℕ}
structure Over (S₀ : ThresholdIndexedPath A.d₀ n) (S : SubobjectIntervalQuotient A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * log_discriminant A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.residue_polynomial_1 = S₀.residue_polynomial_1 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ThetaAdditionLaw = S₀.ThetaAdditionLaw ∧
      S.auxiliary_matrix_minor = S₀.auxiliary_matrix_minor ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def quotient_lift_of_exact_fibre_bounds : Prop := ∀ {A : MaskedCoefficientBounds} {n : ℕ} (S₀ : ThresholdIndexedPath A.d₀ n)
    (ξ : ∀ P : Nat.Primes, local_measure_index (p := P) (A.A₀.res P) n),
  EquivariantRadialContraction A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ExactFibreBounds (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubobjectIntervalQuotient A n,
      Over S₀ S

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
