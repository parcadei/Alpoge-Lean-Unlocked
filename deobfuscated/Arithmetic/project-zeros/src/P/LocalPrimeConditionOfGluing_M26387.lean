module

public import P.IsCoordinateAutomorphism_M94169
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

def prime_finset_condition_5 : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x y : Mri_100 L), SquareCornerBounds x y 0 → x = y

def square_corner_estimate_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | fiber_irreducibility_condition 1 0 N} x → X.Over {N | fiber_irreducibility_condition 1 0 N} y →
  SquareCornerBounds ((x ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) ((y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) c → SquareCornerBounds x y c

def finite_prime_bound_finset_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (𝒩 : Set (WeightedIrreducibilityBounds p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → filtration_converges_at_prime p x y → X.Over 𝒩 y

def prime_family_condition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : prime_residue_space_3 p), w 0 = 0 →
  ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ u, l.1 0 = 0) ∧ (assemble_padic_terms u).SubmodulePreorder (m + 1) w

def word_point_eq_of_residue_preorder : Prop := prime_measure_square_corner_bounds → prime_family_condition_4 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (w w' : prime_residue_space_3 p),
  w 0 = 0 → w' 0 = 0 → w.SubmodulePreorder (m + 1) w' → O.pt w = O.pt w'

def local_prime_condition_of_gluing : Prop := prime_measure_square_corner_bounds → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (a : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ),
  a 0 = 0 → matrix_absolute_value_condition_1 a → j ≤ m + 1 → local_prime_condition_3 O (assemble_polynomial_family a) j (X.ζ (homogeneous_gluing_base_change a j))

def prime_subset_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (g : fib_100 p m) (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → local_prime_condition_3 O v j y → local_prime_condition_3 O (fiber_action g v) j (X.a g • y)

def finite_prime_condition_19 : Prop := prime_measure_square_corner_bounds → square_corner_estimate_1 → finite_prime_bound_finset_condition → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (O : PadicWordEvaluation X) (a : ℕ) (t : (padic_matrix_set_transform p)ˣ)
  (v : prime_residue_space_3 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → local_prime_condition_3 O v j y →
  ∃ y', local_prime_condition_3 O (v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a)) j y' ∧
    filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) y'

def coordinate_automorphism_fixes_glued_point : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (g : fib_100 p m) (i : ℕ) (a : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ),
  a 0 = 0 → a i = 0 → is_coordinate_automorphism g i → X.a g • X.ζ (homogeneous_gluing_base_change a j) = X.ζ (homogeneous_gluing_base_change a j)

def prime_set_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : fib_100 p m) (i : ℕ), is_coordinate_automorphism s i → g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 →
  g.1 (lie_preservation_equations i) = lie_preservation_equations i → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → aeval_preserves_congruence g (hyp 1 i) = hyp 1 i → s * g = g * s

def transformed_unit_action_fixed_point_condition : Prop := prime_measure_square_corner_bounds → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (s : fib_100 p m) (i a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (y y' : Ω.F),
  is_coordinate_automorphism s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) y' → X.a s • y' = y'

def mem_of_admissible_residue_vanishing : Prop := submodule_residue_condition → prime_residue_condition_4 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (prime_residue_space_3 p)),
  (∀ a : weighted_polynomial_submodule_of_lattice_pairs p m, matrix_absolute_value_condition_1 a → (∀ f ∈ F, a f = 0) → assemble_polynomial_family a ∈ C) →
  (∀ v v' : prime_residue_space_3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.SubmodulePreorder (m + 1) v' → v' ∈ C) →
  (∀ (g : fib_100 p m) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (lie_preservation_equations f) = lie_preservation_equations f ∧ aeval_preserves_congruence g (hyp 1 f) = hyp 1 f) → fiber_action g v ∈ C) →
  (∀ (a : ℕ) (t : (padic_matrix_set_transform p)ˣ) (v : prime_residue_space_3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a) ∈ C) →
  ∀ v : prime_residue_space_3 p, v.admissible_residue → (∀ f ∈ F, v f = 0) → v ∈ C

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
