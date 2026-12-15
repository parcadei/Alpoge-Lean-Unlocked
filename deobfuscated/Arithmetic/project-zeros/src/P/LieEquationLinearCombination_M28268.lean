module

public import P.EquivariantActionOfCompatibility_M38262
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

def measured_prime_family_of_congruence_lines : Prop := (equivariant_prime_family_principle fun X => Nonempty (CongruenceLineFamily X)) →
  even_theta_bound_1 fun S U lam m => Nonempty (MeasuredPrimeFamily S U lam m)

def prime_power_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → characteristic_locus → ZMod (p ^ (m + 1))), siegel_uniformization_1 (fun ω α => Z α ω) →
    ∀ k, prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = Z k

def prime_residue_condition_6 : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : MeasuredPrimeFamily S U lam m) (h h' : configuration_permutation_subgroup) (g : fib_100 p m) (v : prime_residue_space_3 p) (j : ℕ), v 0 = 0 → v.admissible_residue → j ≤ m + 1 →
    g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → prime_power_lift_condition_reindex h' (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      prime_power_lift_condition_reindex h (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (g.1 (lie_preservation_equations l)))) →
    h' • induced_element_map R.hφ (R.Λ.line v j) = h • induced_element_map R.hφ (R.Λ.line (fiber_action g v) j)

def modular_residue_condition_1 : Prop := residue_subgroup_condition → prime_residue_condition_6

def lie_equation_linear_combination : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → characteristic_locus → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), siegel_uniformization_1 (fun ω α => Z α ω) →
    siegel_uniformization_1 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : fib_100 p m, g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 ∧ aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (lie_preservation_equations (split_two_indices A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (lie_preservation_equations (split_two_indices A' β) : weighted_polynomial_submodule_of_lattice_pairs p m)

def modular_prime_condition : Prop := even_theta_bound_1 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → siegel_uniformization_1 (fun ω α => E α ω) →
    (∀ k, norm_kronecker_eq_mul (fun j => a (α, j)) (k + i) ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) k) →
    S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) E a

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
