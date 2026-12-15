module

public import P.SubmodulePreorder_M44948
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsBoundedCounterexampleCondition_M79179
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def block_witt_lift_support_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
    S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l) =
        S.co (recursive_weight_bound U) lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ lam • PrimeLocalAnalysis.finite_coordinate_element W {signed_matrix_term p m ι l} ∧
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι l} (S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) l))

def prime_power_residue_action_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n)
  (ξ : local_measure_index W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (l : A) (N : Sig_100 W.M) (h : configuration_permutation_subgroup),
    siegel_uniformization_1 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => prime_power_lift_condition_reindex h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_ring p)) a, IntegralDifferentialBasis w →
      h • ξ Z w a = ξ (fun α => prime_power_lift_condition_reindex h (Z α)) w a) →
    level_set_compatibility ζ ξ Z l N → level_set_compatibility ζ ξ (fun α => prime_power_lift_condition_reindex h (Z α)) l (Sig_100.map (W.ratio_multiplier_eq h) N)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
