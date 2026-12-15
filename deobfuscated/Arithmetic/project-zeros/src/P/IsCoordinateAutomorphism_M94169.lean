module

public import P.SubmodulePreorder_M44948
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

def local_prime_condition_3 (O : PadicWordEvaluation X) (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | fiber_irreducibility_condition 1 0 N} y ∧
    (y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))

def is_coordinate_automorphism (g : fib_100 p m) (i : ℕ) : Prop := ∀ l, g.1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap 0 i l)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
