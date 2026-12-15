import P.AuxiliaryCompatibilityCondition_M11260
import P.NumberFieldPrimeBound_M99587

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

def masked_local_mass (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.disjoint_average_norm_dist_bounds ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def local_pairing_eq_sum : Prop :=
  ∀ (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    A.B.homogeneous_gradient_estimate ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (masked_local_mass A ℓ y z R i).toReal

def summable_log_prime_measure : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ) (i : ℤ), A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    (∀ ℓ, masked_local_mass A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (masked_local_mass A ℓ y z R i).toReal

def binary_degree_defect : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    prime_weight_threshold_condition (fun ℓ => A.B.homogeneous_gradient_estimate ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def local_step_measure_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.Pol_101 →+* witt_vector_ring P)) (i : ℤ), A.type_a_weight_parity_condition y →
    A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    ∑ τ ∈ s, Con_101.rel ((A.map_105 ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.map_105 ⟨P, τ⟩ y ⊞₂ A.map_105 ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (masked_local_mass A P y z R i).toReal

def local_binary_sum_bound : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.Pol_101 →+* witt_vector_ring P)), A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z →
    weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂Mri_100.theta_add_two_smul (A.map_105 ⟨P, τ⟩ (y ⊞₂ z)) (A.map_105 ⟨P, τ⟩ y ⊞₂ A.map_105 ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.homogeneous_gradient_estimate P y z)

def residue_map_error_bounds : Prop :=
  ∀ (A : MaskedCoefficientBounds) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    A.rooted_direction_relation (fun P => dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2) (fun ℓ => 8 * R * A.B.homogeneous_gradient_estimate ℓ y z) ∧
    A.rooted_direction_relation (fun P => matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) - matrix_family_bilinear_form y z) (fun ℓ => 4 * R * A.B.homogeneous_gradient_estimate ℓ y z)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
