module

public import P.LieEquationLinearCombination_M28268
public import P.BlockWittLiftSupportCondition_M78548
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

def signed_level_realization {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup) (g : fib_100 p m) (a : ℕ) :
    Sig_100 W.M :=
  Sig_100.map (R.hφ.comp (W.ratio_multiplier_eq h)) (Sig_100.map (R.X.act.action_measure_preserving g) (R.X.padic_value_prime_zpow a))

def signed_level_prime_congruence_condition_1 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) (h : configuration_permutation_subgroup) (g : fib_100 p m) (l : A),
    siegel_uniformization_1 (fun ω α => Z α ω) → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ k, prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) = Z k) →
    ∀ a, (signed_level_realization R h g (split_two_indices A l)).weighted_witt_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) Z a)

def signed_level_prime_residue_bound : Prop := prime_power_condition_4 → prime_residue_condition_6 → even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) (h : configuration_permutation_subgroup) (g : fib_100 p m) (l : A),
    siegel_uniformization_1 (fun ω α => Z α ω) → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ k, prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations (split_two_indices A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_ring p)) a (t : (padic_matrix_set_transform p)ˣ), IntegralDifferentialBasis w →
      filtration_converges_at_prime p (fun D => unit_action_hom ((signed_level_realization R h g (split_two_indices A l)).tor p D (transform_padic_unit D t)) • theta_residue_matrix R Z w a)
        (theta_residue_matrix R Z (scale_witt_column l t w) a)

def prime_congruence_bound : Prop := prime_power_condition_4 → prime_residue_condition_6 → signed_level_prime_congruence_condition_1 → signed_level_prime_residue_bound → block_witt_lift_support_condition → prime_power_residue_action_compatibility →
  even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → characteristic_locus → ZMod (p ^ (m + 1))),
    siegel_uniformization_1 (fun ω α => Z α ω) → siegel_uniformization_1 (fun ω α => Z' α ω) → ∃ V : B → characteristic_locus → ZMod (p ^ (m + 1)),
      siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) ∧ siegel_uniformization_1 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Z V) (.inr b) N ∧
        level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R) (Sum.elim Z' V) (.inr b) N

def signed_level_prime_congruence_condition : Prop := prime_power_condition_4 → prime_residue_condition_6 → signed_level_prime_congruence_condition_1 → signed_level_prime_residue_bound → block_witt_lift_support_condition → prime_power_residue_action_compatibility →
  even_theta_bound_1 fun {p} _ _ {_} _ S U lam m => ∀ R : MeasuredPrimeFamily S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) (theta_residue_matrix R)
        (Function.update (fun k => exists_valuation_comparison_family ι (lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l (exists_valuation_comparison_family ι (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m))) l N ∧
      N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (∑ k, c k • lie_preservation_equations (i k) : weighted_polynomial_submodule_of_lattice_pairs p m)) ∧
      N.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) (i l))

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
