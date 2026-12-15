import P.WittOperatorEval_M00535

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

def number_field_coefficient_condition_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)),
  x.eval (constraint_submodule p dep N y) = (dual_lattice_submodule_1 p dep N y x).dualAnnihilator ∧
  lattice_pair_comparison p dep N y x x' = lattice_pair_distance_1 p dep N y x x' ∧
  0 ≤ lattice_pair_comparison p dep N y x x' ∧ lattice_pair_comparison p dep N y x x' ≤ 1 ∧
  (dual_lattice_submodule_1 p dep N y x' ≤ dual_lattice_submodule_1 p dep N y x → lattice_pair_comparison p dep N y x x' = 0) ∧
  lattice_pair_comparison p dep N y x x'' ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x' x'' ∧
  lattice_pair_comparison p dep N y x (x' ⊓ x'') ≤ lattice_pair_comparison p dep N y x x' + lattice_pair_comparison p dep N y x x'' ∧
  lattice_pair_comparison p dep N y (x ⊔ x') x'' ≤ lattice_pair_comparison p dep N y x x'' + lattice_pair_comparison p dep N y x' x''

def has_polynomial_parametrization : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (v : V) (θ : ℝ) (x' : BoundedLatticePairs (SevenIndexConstraint ι V)) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep),
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N), ∃ h : F * G ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
      (⟨F * G, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule_1 p dep N y x') →
  (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ≤
    lattice_pair_comparison p dep N y (.atom (.t v Finset.univ θ)) x'

def weight_filtration_submodule_inclusion : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → witt_vector_ring p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ ≤ weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) y' (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T') θ

end w_arith.AllDegreesForm_1.DifferentialHypotheses
