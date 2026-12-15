module

public import P.ExistsTeichmullerExpansionModPow_M89365
public import P.BlockWittLiftSupportCondition_M78548
public import P.IsCoordinateAutomorphism_M94169
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.DisjointAverageNormDistBounds_M28661
public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def prime_residue_condition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ) (Λ : CongruenceLineFamily X) (s : fib_100 p m) (i : ℕ)
  (v : prime_residue_space_3 p) (j : ℕ), is_coordinate_automorphism s i → v 0 = 0 → v i = 0 → v.admissible_residue → j ≤ m + 1 →
  X.Over {N | fiber_irreducibility_condition 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations i) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i)) =
      X.a s • Λ.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i))

def prime_residue_estimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : fib_100 p m, is_coordinate_automorphism s i

def prime_residue_constraint : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : fib_100 p m) (v : prime_residue_space_3 p) (i : ℕ), v 0 = 0 →
  g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 → v.admissible_residue →
  (fiber_action g v) 0 = 0 ∧ (fiber_action g v).admissible_residue ∧ ((∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0) → (fiber_action g v) i = 0) ∧
    ∀ c : witt_vector_ring p, fiber_action g (c • v) = c • fiber_action g v

def exists_fixed_index_outside_finset : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : configuration_permutation_subgroup) (L : Finset ℕ),
  ∃ i ∉ L, prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) ∧ ∀ x : W.M.F, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x

def weighted_chart_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ∧
      PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} (S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)))

def prime_residue_condition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : configuration_permutation_subgroup) (a a' : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ), matrix_absolute_value_condition_1 a → matrix_absolute_value_condition_1 a' → j ≤ m + 1 → prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι a) = exists_valuation_comparison_family ι a' →
    h • S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a j) = S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change a' j)

def exists_padic_term_list : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : prime_residue_space_3 p),
  ∃ u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • lie_preservation_equations k) ∧
    (assemble_padic_terms u).SubmodulePreorder (m + 1) w

def residue_fiber_error_reduction : Prop := exists_teichmuller_expansion_mod_pow → exists_padic_term_list

def residue_span_estimate : Prop := block_witt_lift_support_condition → prime_residue_condition_19 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (h : configuration_permutation_subgroup) (g s : fib_100 p m) (i E : ℕ) (u : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)), is_coordinate_automorphism s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι l.1) = exists_valuation_comparison_family ι (g.1 l.1)) →
    prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) → (∀ x : W.M.F, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x) →
    h • induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E u) = induced_element_map hφ (X.a s • X.exists_uniform_valuation_bound_of_is_algebraic E (u.map fun l => (g.1 l.1, l.2)))

def prime_residue_relation_1 : Prop := prime_measure_square_corner_bounds → exists_padic_term_list → residue_span_estimate → block_witt_lift_support_condition → prime_residue_condition_19 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (O : PadicWordEvaluation X) (h : configuration_permutation_subgroup) (g s : fib_100 p m) (i : ℕ) (w : prime_residue_space_3 p), is_coordinate_automorphism s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (lie_preservation_equations 0) = lie_preservation_equations 0 → aeval_preserves_congruence g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (lie_preservation_equations l) i = 0 ∧ prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (g.1 (lie_preservation_equations l))) →
    prime_power_lift_condition_reindex h (exists_valuation_comparison_family ι (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) = exists_valuation_comparison_family ι (lie_preservation_equations i) → (∀ x : W.M.F, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} x → h • x = x) →
    h • induced_element_map hφ (X.a s • O.pt w) = induced_element_map hφ (X.a s • O.pt (fiber_action g w))

def prime_residue_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : EquivariantPrimeFamily m Ω κ)
  (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), (∀ N, weighted_bound_condition N → induced_element_map hφ (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : Sig_100 W.M), X.Over {N | fiber_irreducibility_condition 1 i N} y → PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.up →
    PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.exi_145 → n.weighted_witt_matrix_condition (induced_element_map hφ y)

def configuration_action_preservation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (h : configuration_permutation_subgroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : Sig_100 W.M) (x : W.M.F), h • n.up = n.up → h • n.exi_145 = n.exi_145 → n.weighted_witt_matrix_condition x → n.weighted_witt_matrix_condition (h • x)

def prime_residue_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) [W.IsDense] (D : CommonMeasureFamily W) (S : DerivationEmbeddingInvariance D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ ima_100 p → AffineRelationSystem p (recursive_weight_bound U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : Sig_100 W.M, PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.up → PrimeLocalAnalysis.supported_on_variables {signed_matrix_term p m ι i} n.exi_145 →
      n.weighted_witt_matrix_condition x ∧ n.weighted_witt_matrix_condition y) →
    (x ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) =
      (y ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) k)) ⊞₂ S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) → x = y

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
