import P.SingletonHeightBoundIff_M47935

section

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

def analytic_function_subring : Prop := ∀ (A : DenseRationalPlaceSystem) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 v → dist (A.map_105 P y) w ≤ e →
  is_term_conditional_prod (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end w_arith.E.ArithmeticHypotheses

namespace w_arith.E.ArithmeticHypotheses

def multivariate_elimination_hypothesis : Prop := sublattice_degree_inequalities → singleton_height_bound_iff
def lie_word_functionals_of_exponents : Prop := extended_lie_algebra → sublattice_degree_inequalities → singleton_height_bound_iff → lie_word_functionals
def prescribed_valuation_weights_of_polynomial_data : Prop := maximal_valuation_difference → has_prescribed_valuation_weights_1
def controlled_product_condition : Prop := number_field_prime_condition → weighted_residue_transform → finite_encoding_bound
def prime_weight_condition : Prop := finite_encoding_bound → analytic_function_subring

end w_arith.E.ArithmeticHypotheses
