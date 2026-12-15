module

public import P.ExistsAlgClosedValuationExtension_M27266
import P.SupHasFiniteProjectionAction_M01327

@[expose] public section

noncomputable section
namespace Ari_102

theorem Full_1.exists_join_preserving_place_system (Z : Full_1) : ∃ A : DenseRationalPlaceSystem, ∀ ℓ : Nat.Primes, ∀ U ∈ A.arithmetic_bounds_of_common_scale, ∀ U' ∈ A.arithmetic_bounds_of_common_scale,
    A.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') = A.disjoint_average_norm_dist_bounds ℓ U ⊔ A.disjoint_average_norm_dist_bounds ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ := fun ℓ => (Z.exists_chart_denominator_outside_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, ResidueFieldSpecialization Z.rational_measure_action (D P).prime_measure_data_1 (prime_field_alg_closure P) :=
    fun P => ((D P).paired_bound_of_eight_dvd P).some
  refine ⟨{
    toNormalizedMeasureAction := Z.rational_measure_action
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).prime_measure_data_1.exists_alg_closed_valuation_extension Z.rep.mass
    pointwise_refl := fun _ => rfl
    exists_monic_annihilator_of_commute := fun ℓ => (D ℓ).prime_condition_of_integral_family ℓ.2
    disjoint_average_norm_dist_bounds := fun ℓ => (D ℓ).prime_measure_data_1.disjoint_average_norm_dist_bounds
    pointwise_eq := fun _ _ => rfl
    prime_congruence_1 := fun ℓ => (D ℓ).prime_measure_data_1.pure
    prime_comparison_eq := fun ℓ => (D ℓ).prime_measure_data_1.sum_index_submodule
    local_lattice_map_eq_inf := fun ℓ => (D ℓ).prime_measure_data_1.comap
    local_subspace_map := fun ℓ => (D ℓ).prime_measure_data_1.map
    exists_universal_polynomial_system := fun ℓ => (D ℓ).act
    finite_set_identity_at_prime := fun ℓ g _ _ S => (D ℓ).average_equivariant ℓ.2 g S
    exists_prime_matrix := Z.arithmetic_bounds_generated_family D
    res := fun P => (r P).res
    red := fun P => (r P).red
    eventually_exists_bounded_ratio_multiplier_1 := fun P => (r P).eventually_exists_bounded_ratio_multiplier_1
    residue_mem_adjoin := fun P => (r P).residue_mem_adjoin
    specialize_action := fun P => (r P).specialize_action
    scalar_extension_subspace_comparison := fun P => (r P).scalar_extension_subspace_comparison
    relation_bound_map_int_matrix := fun P => (r P).relation_bound_map_int_matrix }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full_1.Local_1.step_bound_le_sup ℓ.2 (D ℓ) hx hx' a a'

end Ari_102
