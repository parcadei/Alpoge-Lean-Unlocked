import P.ConjugateTorusForms_M84160
import P.PairingAndFueterPolyaErrorBounds_M09089

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def exists_unit_coords_same_valuation : G.NormalizedWeightCoordinates dep → G.NormalizedWeightCoordinates dep → witt_vector_ring p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def characteristic_weight_submodule (ξ : local_measure_index W n) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)) (z : ι → witt_vector_ring p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) 1 ⟨z, exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def prime_measure_condition_8 (n k : ℕ) (s : RationalUltrascale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) {V : Type}
    (y : V → ι → witt_vector_ring p), ExactFibreBounds ζ ξ (σ ^ 2) l → siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ ultrascale_value ξ Z w σ s ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
      matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ k →
      |Con_101.rel (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (lattice_pair_element ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        ultrascale_value ξ Z w σ s * lattice_pair_comparison p dep (s.N * σ) y x x'| ≤ 1 / k * ultrascale_value ξ Z w σ s

def prime_measure_bound_13 (n k : ℕ) (s : RationalUltrascale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)) {V : Type} (y : V → ι → witt_vector_ring p), ExactFibreBounds ζ ξ (σ ^ 2) l →
    siegel_uniformization_1 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ s ∧ ∀ x x' : BoundedLatticePairs (SevenIndexConstraint ι V), x.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) →
      x'.box_parametrization_principle (SevenIndexConstraint.AffineRelationSystem k) → matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ k →
      |Con_101.rel (lattice_pair_element ξ E (exists_unit_coords_same_valuation dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (lattice_pair_element ξ E (exists_unit_coords_same_valuation dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ s * lattice_pair_comparison p dep (s.N * σ) y x x'| ≤
        1 / k * ultrascale_value ξ E (exists_unit_coords_same_valuation dep p) σ s
end Constants

def PolynomialValueReconstruction : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily_1.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily_1.pairing_bound_1 (E.ConstantFamily_1.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.AffineRelationSystem (transform_germ_unique dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) P.N)) →
  prime_measure_condition_8 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def half_volume_threshold_condition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily_1.o097893 dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily_1.pairing_bound_1 (E.ConstantFamily_1.o097893 dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : HomogeneousEliminationData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.AffineRelationSystem (transform_germ_unique dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) P.N)) →
  prime_measure_bound_13 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
