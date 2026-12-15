module

public import P.ModularMatrixBound_M34014
public import P.SignedLevelRealization_M88912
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

theorem prime_polynomial_system_estimate (data : measured_prime_family_of_congruence_lines) (h_arg_5168 : prime_power_condition_4) (move : modular_residue_condition_1) (base : modular_matrix_condition_23)
    (congr : modular_matrix_bound_2) (modular_action_equivariance : residue_matrix_condition_1) (names : lie_equation_linear_combination) (pull : residue_matrix_property_3) (the_104 : signed_level_prime_congruence_condition_1)
    (h_arg_7339 : signed_level_prime_residue_bound) (scaled_box_comparison : prime_congruence_bound) (finite_polynomial_system_estimate : modular_prime_condition) (second : signed_level_prime_congruence_condition) (h_arg_9450 : block_witt_lift_support_condition)
    (field_tower_polynomial_criterion : prime_power_residue_action_compatibility) : local_index_witness_of_congruence_lines := by
  intro _ exists_polynomial_lift_with_support lines p _ _ W _ D S U lam m hU hI ok
  have h_mem_2556 : prime_residue_condition_6 := move exists_polynomial_lift_with_support
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨theta_residue_matrix R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_arg_5168 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a int_109 h_mem_505 hw
    exact pull h_arg_5168 h_mem_2556 names p W D S U lam m hU hI ok R Z L w a int_109 h_mem_505 hw
  · intro A σ _ _ _ Z w a g int_109 hw
    exact modular_action_equivariance h_arg_5168 h_mem_2556 p W D S U lam m hU hI ok R Z w a g int_109 hw
  · intro A σ _ _ _ Z w w' a int_109 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a int_109 hw hc
  · intro A _ _ Z l int_109
    have e0 : (1 : fib_100 p m).1 (lie_preservation_equations 0) = lie_preservation_equations 0 := rfl
    have e1 : aeval_preserves_congruence (1 : fib_100 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, prime_power_lift_condition_reindex (equivariant_action_of_compatibility m Z) (exists_valuation_comparison_family (Function.Embedding.refl ℕ) ((1 : fib_100 p m).1 (lie_preservation_equations (split_two_indices A k)))) = Z k :=
      h_arg_5168 p m Z int_109
    exact ⟨_, the_104 p W D S U lam m hU hI ok R Z _ 1 l int_109 e0 e1 spec,
      h_arg_7339 h_arg_5168 h_mem_2556 p W D S U lam m hU hI ok R Z _ 1 l int_109 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' int_109 hZ'
    exact scaled_box_comparison h_arg_5168 h_mem_2556 the_104 h_arg_7339 h_arg_9450 field_tower_polynomial_criterion p W D S U lam m hU hI ok R Z Z' int_109 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact finite_polynomial_system_estimate p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_arg_5168 h_mem_2556 the_104 h_arg_7339 h_arg_9450 field_tower_polynomial_criterion p W D S U lam m hU hI ok R ι i l c hc

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
