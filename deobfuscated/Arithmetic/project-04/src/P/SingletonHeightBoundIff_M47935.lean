module

public import P.LogQuadraticBound_M44660
public import P.TendstoNormalizedShift_M35449
public import P.ShiftFiltrationBound_M65033
public import P.WittCoordinateLift_M41727
public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.DifferentiableAtJacobianDet_M89238
public import P.SmulStepBounds_M47387
public import P.IntegralFactorOfCommutingTransform_M78307
public import P.PrimeWeightBoundOfUniformEstimate_M95573
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.CompactChartDensityGluing_M69642
public import P.Place_M18843
public import P.ImageTopEqPower_M50779
public import P.FieldRangeLeOfRatiosGenerate_M75980

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

def subobject_comparison_value (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * FinitePrimeBounds_1.subspace_pair_weight ℓ (φ * m.factorization ℓ) U U'

theorem subobject_comparison_value_eq {R : UltrafilterScale} (S : ResidueDerivationData R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.subobject_comparison_value m φ U U' = subobject_comparison_value S.A m φ U U' := rfl

def subspace_pair_measure (A : DenseRationalPlaceSystem) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U'

def atom_count {α : Type} : BoundedLatticePairs α → ℕ
  | .atom _ => 1
  | .sup x y => atom_count x + atom_count y
  | .inf x y => atom_count x + atom_count y

def lattice_pair_atom_weight_sum {α : Type} (g : α → ℝ) : BoundedLatticePairs α → ℝ
  | .atom a => g a
  | .sup x y => lattice_pair_atom_weight_sum g x + lattice_pair_atom_weight_sum g y
  | .inf x y => lattice_pair_atom_weight_sum g x + lattice_pair_atom_weight_sum g y

def local_lattice_cost (A : DenseRationalPlaceSystem) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : BoundedLatticePairs α → ℝ
  | .atom _ => 0
  | .sup x y => local_lattice_cost A P f x + local_lattice_cost A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f)
  | .inf x y => local_lattice_cost A P f x + local_lattice_cost A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f)

def decode_assignment : Prop := ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ subobject_comparison_value A m φ U U' ∧ subobject_comparison_value A m φ U U' ≤ Real.log m * φ * rel U U'

def double_block_equiv : Prop := ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' h_arg_1029 : A.M.Sub Unit), 0 ≤ φ →
  subobject_comparison_value A m φ U h_arg_1029 ≤ subobject_comparison_value A m φ U U' + subobject_comparison_value A m φ U' h_arg_1029

def indexed_polynomial_row : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.GeneratedSublattice U → A.GeneratedSublattice U' →
  subobject_comparison_value A m φ (U ⊔ U') V ≤ subobject_comparison_value A m φ U V + subobject_comparison_value A m φ U' V + subspace_pair_measure A U U' ∧
  subobject_comparison_value A m φ V (U ⊓ U') ≤ subobject_comparison_value A m φ V U + subobject_comparison_value A m φ V U' + subspace_pair_measure A U U'

def finite_prime_condition_5 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.GeneratedSublattice U → A.GeneratedSublattice U' →
  Real.log m * φ * rel U U' - subobject_comparison_value A m φ U U' ≤ subspace_pair_measure A U U'

def finitary_prime_condition : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.GeneratedSublattice U → A.GeneratedSublattice U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - subobject_comparison_value A (m f) (φ f) U U') ≤ subspace_pair_measure A U U'

def sublattice_degree_inequalities : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
  0 ≤ subspace_pair_measure A U U' ∧ subspace_pair_measure A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def singleton_height_bound_iff : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : BoundedLatticePairs α),
  x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) → A.GeneratedSublattice (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ atom_count x * (D + 4)

def extended_lie_algebra : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def singleton_height_prime_set_condition : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def maximal_valuation_difference : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
  is_term_conditional_prod (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.prime_local_discrepancy P U U' ∧
  is_term_conditional_prod (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.prime_local_discrepancy P U U'

def has_prescribed_valuation_weights_1 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : BoundedLatticePairs α), x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a)) →
  is_term_conditional_prod (A.red P (x.eval f)) (x.eval V) ≤ lattice_pair_atom_weight_sum (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + local_lattice_cost A P f x

def lie_word_functionals : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : BoundedLatticePairs α),
  x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ atom_count x * (4 + atom_count x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → local_lattice_cost A P f x ≤ atom_count x * η

end w_arith.E.ArithmeticHypotheses
