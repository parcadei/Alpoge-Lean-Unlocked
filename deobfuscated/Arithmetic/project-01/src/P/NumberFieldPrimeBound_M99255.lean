import P.NumberFieldCoordinateConditions_M65658
import P.NumberFieldMeasureHypothesis_M03082

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def subobject_lattice_and_prime_index_laws : Prop :=
  ∀ A : MaskedCoefficientBounds, (∀ S : A.M.Sub Unit, A.GeneratedSublattice S → threshold_vanishing_and_translation.Num_100 (transfer_coordinates S)) ∧
    ∀ a b : threshold_vanishing_and_translation A, threshold_vanishing_and_translation.Num_100 a → threshold_vanishing_and_translation.Num_100 b → threshold_vanishing_and_translation.Num_100 (a ⊔ b) ∧ threshold_vanishing_and_translation.Num_100 (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index a ℓ).toReal + ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.prime_local_discrepancy ℓ a.1 b.1

def descending_filtration_convolution_lower_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, arithmetic_coordinate_condition.BoundedDescendingFiltration r Y → arithmetic_coordinate_condition.BoundedDescendingFiltration r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.GeneratedSublattice (Y j) ∧ A.GeneratedSublattice (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (threshold_vanishing_and_translation.index (indexed_subobject_measure r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (arithmetic_coordinate_condition.conv r Y Z i)

def number_field_prime_bound_1 : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → scale_radius_condition_1 y δ R → scale_radius_condition_1 z δ R →
    A.B.homogeneous_gradient_estimate ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((indexed_subobject_measure ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def number_field_prime_arithmetic_condition : Prop :=
  ∀ (A : MaskedCoefficientBounds) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → scale_radius_condition_1 y δ R → scale_radius_condition_1 z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.GeneratedSublattice S → A.GeneratedSublattice S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.prime_local_discrepancy ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.homogeneous_gradient_estimate ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def prime_norm_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → scale_radius_condition_1 y δ R → scale_radius_condition_1 z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.exi_101 ℓ).compact_chart_density_gluing n = 0 →
      (A.exi_101 ℓ).b y n + (A.exi_101 ℓ).b z n - A.B.homogeneous_gradient_estimate ℓ y z ≤ (A.exi_101 ℓ).b (y ⊞₂ z) n

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
