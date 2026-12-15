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
    normalized_gap_basis_additivity I E (configuration_measure Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact Ari_102.configuration_measure_add Z.mass _ Z.F

theorem NormalizedConfigurationModel.configuration_measure_condition {F : Flat} (Z : NormalizedConfigurationModel F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) :
    tensor_representation_integral_matrix_condition I E (configuration_measure Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [theta_functional_eq]
  refine (jacobian_identity_eq_sum Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [WeightedPrimeFamily.finite_filtration_action_eq_zero Z.normal (hx _).1 (hx _).2.1]

theorem configuration_family_conditions (J : prime_measure_space_type indexed_three_by_three_matrix)
    (h : ∀ (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix,
      (∀ ℓ ∈ P, IntegralMatrixBounds I E (Δ ℓ) J ℓ ∧ normalized_gap_basis_additivity I E (Δ ℓ) ∧ tensor_representation_integral_matrix_condition I E (Δ ℓ)) ∧ prime_matrix_family_condition I E J P Δ) :
    ∃ Δ, PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset indexed_three_by_three_matrix × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset indexed_three_by_three_matrix × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, WeightedPrimeFamily.prime_scale_comparison_of_eventual_mem (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end Ari_102.FiniteConfigurations
