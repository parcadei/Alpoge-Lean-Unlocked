module

public import P.SingletonHeightBoundIff_M47935

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101
open Ari_102.number_field_zeta_condition.ResidueDerivationData (ultrametric_theta_torsion_criterion)

def number_field_prime_condition : Prop := ∀ (d b b' : ℝ), 0 < d →
  |matrix_scale_bound d b - matrix_scale_bound d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def weighted_residue_transform : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : Mri_100 L) (v : ℝ≥0), 0 < v →
  y.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = matrix_scale_bound (Real.sqrt v) c

def finite_encoding_bound : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x w : Mri_100 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  is_term_conditional_prod (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def analytic_function_subring : Prop := ∀ (A : DenseRationalPlaceSystem) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v → dist (A.map_105 P y) w ≤ e →
  is_term_conditional_prod (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def coordinate_sublattice_2 : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def prime_weight_condition_4 : Prop := ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → subobject_comparison_value A m φ (w.exists_maximal_ideal_of_valuation.step a) (w'.exists_maximal_ideal_of_valuation.step (a - φ)) ≤ ∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ *
    dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w'))

def section_evaluation_linear : Prop := ∀ (A : DenseRationalPlaceSystem) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → subobject_comparison_value A m φ (w.exists_maximal_ideal_of_valuation.step a) (w'.exists_maximal_ideal_of_valuation.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ ultrametric_theta_torsion_criterion m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def AdmissibleHeightParameters : Prop := ∀ (A : DenseRationalPlaceSystem) (y : A.M.F) (a : ℤ) (k : ℕ), A.type_a_weight_parity_condition y →
  A.type_a_weight_parity_condition (NumberFieldApproximationData.ring_complexity_filtration_1 (a : ℝ) (k : ℝ≥0) y) ∧ A.type_a_weight_parity_condition (NumberFieldApproximationData.lattice_filtration (a : ℝ) (k : ℝ≥0) y)

def filtration_degree_additivity : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), weighted_atlas_transform.is_bounded_integral_filtration y ρ →
  d.D (NumberFieldApproximationData.lattice_filtration (a : ℝ) (k : ℝ≥0) y) + d.D (NumberFieldApproximationData.ring_complexity_filtration_1 (a : ℝ) (k : ℝ≥0) y) = d.D y

def SeparatingCoordinateFamily : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (NumberFieldApproximationData.ring_complexity_filtration_1 (a : ℝ) (k : ℝ≥0) y)

end w_arith.E.ArithmeticHypotheses

namespace w_arith.E.ArithmeticHypotheses

def multivariate_elimination_hypothesis : Prop := sublattice_degree_inequalities → singleton_height_bound_iff
def lie_word_functionals_of_exponents : Prop := extended_lie_algebra → sublattice_degree_inequalities → singleton_height_bound_iff → lie_word_functionals
def prescribed_valuation_weights_of_polynomial_data : Prop := maximal_valuation_difference → has_prescribed_valuation_weights_1
def controlled_product_condition : Prop := number_field_prime_condition → weighted_residue_transform → finite_encoding_bound
def prime_weight_condition : Prop := finite_encoding_bound → analytic_function_subring
def prime_norm_condition_1 : Prop := coordinate_sublattice_2 → prime_weight_condition_4 → section_evaluation_linear

end w_arith.E.ArithmeticHypotheses

