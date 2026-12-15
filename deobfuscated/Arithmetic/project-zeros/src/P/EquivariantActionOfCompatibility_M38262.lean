module

public import P.SubmodulePreorder_M44948
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.EtaleSolutionProductRatio_M96269
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}

structure MeasuredPrimeFamily (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : Fin_101.{0} (padic_matrix_set_transform p)
  X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))
  φ : Ω.toint_102.Hom W.M.toint_102
  hφ : Fin_101.is_measure_preserving φ
  val : ∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam (Function.Embedding.refl ℕ) N
  Λ : CongruenceLineFamily X

def split_two_indices (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def witt_family_invariant {A : Type} [Fintype A] (r : A → witt_vector_ring p) : prime_residue_space_3 p := ∑ k, Finsupp.single (split_two_indices A k) (r k)

open Classical in
def equivariant_action_of_compatibility {A : Type} [Fintype A] (m : ℕ) (Z : A → characteristic_locus → ZMod (p ^ (m + 1))) : configuration_permutation_subgroup :=
  if h : ∃ g : configuration_permutation_subgroup, ∀ k, prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = Z k then h.choose else 1

def theta_residue_matrix {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) : local_measure_index W (m + 1) :=
  fun {_ _} _ _ Z w a => equivariant_action_of_compatibility m Z • PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun α => PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1))

def signed_level_realization_2 {S : DerivationEmbeddingInvariance D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : MeasuredPrimeFamily S U lam m) (h : configuration_permutation_subgroup) (a : ℕ) : Sig_100 W.M :=
  Sig_100.map (R.hφ.comp (W.ratio_multiplier_eq h)) (R.X.padic_value_prime_zpow a)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
