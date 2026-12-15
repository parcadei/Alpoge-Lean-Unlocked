import P.ConstantSizeC_M35199

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def lattice_pair_distance (x x' : BoundedLatticePairs (SevenIndexConstraint ι V)) : ℝ :=
  ((Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule p dep N y x') : ℝ) -
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (dual_lattice_submodule p dep N y x ⊓ dual_lattice_submodule p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N)
end

def exists_dvd_of_box_dimension : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : BoundedLatticePairs (SevenIndexConstraint ι V)),
  x.eval (constraint_submodule_1 p dep N y) = (dual_lattice_submodule p dep N y x).dualAnnihilator ∧
  bounded_complexity_of_uniform_implication p dep N y x x' = lattice_pair_distance p dep N y x x' ∧
  0 ≤ bounded_complexity_of_uniform_implication p dep N y x x' ∧ bounded_complexity_of_uniform_implication p dep N y x x' ≤ 1 ∧
  (dual_lattice_submodule p dep N y x' ≤ dual_lattice_submodule p dep N y x → bounded_complexity_of_uniform_implication p dep N y x x' = 0) ∧
  bounded_complexity_of_uniform_implication p dep N y x x'' ≤ bounded_complexity_of_uniform_implication p dep N y x x' + bounded_complexity_of_uniform_implication p dep N y x' x'' ∧
  bounded_complexity_of_uniform_implication p dep N y x (x' ⊓ x'') ≤ bounded_complexity_of_uniform_implication p dep N y x x' + bounded_complexity_of_uniform_implication p dep N y x x'' ∧
  bounded_complexity_of_uniform_implication p dep N y (x ⊔ x') x'' ≤ bounded_complexity_of_uniform_implication p dep N y x x'' + bounded_complexity_of_uniform_implication p dep N y x' x''

def term_presentation_condition : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : BoundedLatticePairs (SevenIndexConstraint ι V)) (F : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep),
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) dep (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N), ∃ h : F * G ∈ uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N,
      (⟨F * G, h⟩ : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ∈ dual_lattice_submodule p dep N y x') →
  (Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N)) : ℝ) /
      Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) ≤
    bounded_complexity_of_uniform_implication p dep N y (.atom (.t v Finset.univ θ)) x'

end w_arith.ConstantTuple_1
