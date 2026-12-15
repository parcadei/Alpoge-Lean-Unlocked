module

public import P.LieEquationLinearCombination_M28268
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def modular_matrix_condition_23 : Prop := prime_power_condition_4 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ (m + 1))) a, siegel_uniformization_1 (fun ω α => E α ω) →
    theta_residue_matrix R E 1 a = S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) E a

def modular_matrix_bound_2 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (witt_vector_ring p)) a, siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w →
    (∀ α l, (p : witt_vector_ring p) ^ (m + 1) ∣ w α l - w' α l) → theta_residue_matrix R Z w a = theta_residue_matrix R Z w' a

def residue_matrix_condition_1 : Prop := prime_power_condition_4 → prime_residue_condition_6 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) (w : Matrix σ A (witt_vector_ring p)) a
    (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => Z α ω) → IntegralDifferentialBasis w → g • theta_residue_matrix R Z w a = theta_residue_matrix R (fun α => prime_power_lift_condition_reindex g (Z α)) w a

def residue_matrix_property_3 : Prop := prime_power_condition_4 → prime_residue_condition_6 → lie_equation_linear_combination → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : MeasuredPrimeFamily S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → characteristic_locus → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_ring p)) a, siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IntegralDifferentialBasis w →
    theta_residue_matrix R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      theta_residue_matrix R Z (w * L.map (Int.cast : ℤ → witt_vector_ring p)) a

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
