module

public import P.FlatTensorRepresentation_M30288
import P.ThetaFunctionalEq_M21999
import P.ResidueBoundNonneg_M47178
import P.ScaleStepHypotheses_M76109

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem NormalizedConfigurationModel.configuration_measure_add {F : Flat} (Z : NormalizedConfigurationModel F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) :
    normalized_gap_basis_additivity I E (configuration_measure Z.F) := fun s s' hs hs' => Ari_102.configuration_measure_add Z.mass _ Z.F s s' hs hs'

theorem NormalizedConfigurationModel.configuration_measure_condition {F : Flat} (Z : NormalizedConfigurationModel F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) :
    tensor_representation_integral_matrix_condition I E (configuration_measure Z.F) := fun x β hx => by
  refine (theta_functional_eq Z.F _).trans ((jacobian_identity_eq_sum Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [WeightedPrimeFamily.finite_filtration_action_eq_zero Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem configuration_family_conditions (J : prime_measure_space_type indexed_three_by_three_matrix)
    (h : ∀ (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix,
      (∀ ℓ ∈ P, IntegralMatrixBounds I E (Δ ℓ) J ℓ ∧ normalized_gap_basis_additivity I E (Δ ℓ) ∧ tensor_representation_integral_matrix_condition I E (Δ ℓ)) ∧ prime_matrix_family_condition I E J P Δ) :
    ∃ Δ, PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain J Δ := by
  let U : Ultrafilter (Finset indexed_three_by_three_matrix × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have eventually_ge_hyperfilter : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : WeightedPrimeFamily.CofinalNamesAndLevels U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (eventually_ge_hyperfilter (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (eventually_ge_hyperfilter (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ exp_bound_of_based_comparison star using fun a : Finset indexed_three_by_three_matrix × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, WeightedPrimeFamily.prime_scale_comparison_of_eventual_mem ex (fun ℓ hℓ => (eventually_ge_hyperfilter (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) exp_bound_of_based_comparison star⟩

end Ari_102.FiniteConfigurations
