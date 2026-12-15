import P.PrimeNormCondition_M85545

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def number_field_measure_degree_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) (S S' : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice S' →
    A.finrank_adjoin_le_card_of_galois_labels S + A.finrank_adjoin_le_card_of_galois_labels S' + A.B.exists_padic_embedding S S' - 4 ≤ A.finrank_adjoin_le_card_of_galois_labels (S ⊔ S') + A.finrank_adjoin_le_card_of_galois_labels (S ⊓ S')

def number_field_measure_hypothesis : Prop :=
  ∀ (A : MaskedCoefficientBounds) (S S' : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.prime_local_discrepancy ℓ S S'

def local_mass_supermodular_up_to_discrepancy : Prop :=
  ∀ (A : MaskedCoefficientBounds) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.GeneratedSublattice S → A.GeneratedSublattice S' →
    A.B.local_subspace_mass q S n + A.B.local_subspace_mass q S' n - A.B.prime_local_discrepancy q S S' ≤ A.B.local_subspace_mass q (S ⊔ S') n + A.B.local_subspace_mass q (S ⊓ S') n

def number_field_measure_condition_15 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y : A.M.F) (R : ℕ), weighted_atlas_transform.is_bounded_integral_filtration y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.ArithmeticPrimeBounds
