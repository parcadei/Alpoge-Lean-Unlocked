import P.LogQuadraticBound_M44660
import P.TendstoNormalizedShift_M35449
import P.ShiftFiltrationBound_M65033
import P.WittCoordinateLift_M41727
import P.DegreeBoundOfCoordinatesMem_M44989
import P.DifferentiableAtJacobianDet_M89238
import P.SmulStepBounds_M47387
import P.IntegralFactorOfCommutingTransform_M78307
import P.PrimeWeightBoundOfUniformEstimate_M95573
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.CompactChartDensityGluing_M69642
import P.Place_M18843
import P.ImageTopEqPower_M50779
import P.FieldRangeLeOfRatiosGenerate_M75980

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.PrimeIndexedFamilies
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

def local_pair_weight_1 (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * FinitePrimeBounds_1.subspace_pair_weight ℓ (φ * m.factorization ℓ) U U'

def rational_place_distance (A : DenseRationalPlaceSystem) (U U' : A.M.Sub Unit) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U'

def atom_count_1 {α : Type} : BoundedLatticePairs α → ℕ
  | .atom _ => 1
  | .sup x y => atom_count_1 x + atom_count_1 y
  | .inf x y => atom_count_1 x + atom_count_1 y

def relation_prime_support {α : Type} (g : α → ℝ) : BoundedLatticePairs α → ℝ
  | .atom a => g a
  | .sup x y => relation_prime_support g x + relation_prime_support g y
  | .inf x y => relation_prime_support g x + relation_prime_support g y

def evaluate_prime_expression (A : DenseRationalPlaceSystem) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : BoundedLatticePairs α → ℝ
  | .atom _ => 0
  | .sup x y => evaluate_prime_expression A P f x + evaluate_prime_expression A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f)
  | .inf x y => evaluate_prime_expression A P f x + evaluate_prime_expression A P f y + A.prime_local_discrepancy P (x.eval f) (y.eval f)

def prime_set_condition_3 : Prop := ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ local_pair_weight_1 A m φ U U' ∧ local_pair_weight_1 A m φ U U' ≤ Real.log m * φ * rel U U'

def prime_counting_condition_1 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (φ : ℝ) (U U' h_arg_1029 : A.M.Sub Unit), 0 ≤ φ →
    local_pair_weight_1 A m φ U h_arg_1029 ≤ local_pair_weight_1 A m φ U U' + local_pair_weight_1 A m φ U' h_arg_1029

def finite_prime_condition_4 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    0 ≤ rational_place_distance A U U' ∧ rational_place_distance A U U' ≤ 4 - d.deg U - d.deg U' ∧
    d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def prime_cutoff_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : BoundedLatticePairs α),
    x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) →
      A.GeneratedSublattice (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ atom_count_1 x * (D + 4)

def place_degree_condition_1 : Prop :=
  ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
    ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def prime_support_condition : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ),
  (∀ P ∈ s, 0 ≤ f P) → ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def rational_place_condition_5 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : BoundedLatticePairs α),
    x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ atom_count_1 x * (4 + atom_count_1 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → evaluate_prime_expression A P f x ≤ atom_count_1 x * η

def prime_window_condition_3 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
    is_term_conditional_prod (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.prime_local_discrepancy P U U' ∧
    is_term_conditional_prod (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.prime_local_discrepancy P U U'

def prime_span_condition : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
    (V : α → (A.res P).M.Sub Unit) (x : BoundedLatticePairs α), x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a)) →
    is_term_conditional_prod (A.red P (x.eval f)) (x.eval V) ≤
      relation_prime_support (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + evaluate_prime_expression A P f x

def prime_family_bound_5 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : BoundedLatticePairs α),
    x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ atom_count_1 x * (4 + atom_count_1 x * (D + 4)) / (η * Real.log 2) ∧
      ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
        is_term_conditional_prod (A.red P (x.eval f)) (x.eval V) ≤
          relation_prime_support (fun a => is_term_conditional_prod (A.red P (f a)) (V a)) x + atom_count_1 x * η

def prime_family_condition_8 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |matrix_scale_bound d b - matrix_scale_bound d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def prime_support_bound_1 : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : Mri_100 L) (v : ℝ≥0), 0 < v →
  y.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = matrix_scale_bound (Real.sqrt v) c

def prime_weight_condition_3 : Prop :=
  ∀ (L : Type) [CompleteValuedLattice L] (x w : Mri_100 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    is_term_conditional_prod (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def prime_counting_condition_3 : Prop :=
  ∀ (A : DenseRationalPlaceSystem) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v →
    dist (A.map_105 P y) w ≤ e →
    is_term_conditional_prod (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def prime_set_hypothesis : Prop :=
  prime_set_condition_3 ∧ prime_counting_condition_1 ∧ finite_prime_condition_4 ∧ prime_cutoff_condition ∧
    place_degree_condition_1 ∧ prime_support_condition ∧ rational_place_condition_5 ∧ prime_window_condition_3 ∧ prime_span_condition ∧
    prime_family_bound_5 ∧ prime_family_condition_8 ∧ prime_support_bound_1 ∧ prime_weight_condition_3 ∧
    prime_counting_condition_3

end ExplicitBounds_1.PrimeIndexedFamilies
