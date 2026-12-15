import P.NormalizedWeightCoordinates_M02694
import P.ExistsBoundedEliminantOfInvariantFamil_M15203

set_option autoImplicit false
namespace finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
open finite_scale_index.weighted_degree_sequence_condition

theorem abs_val_form_le : valued_field_tower_condition_1 := fun _ ν K b r hp nonarchimedean_sum_le_one_mul lt hK iso hb r1 => IntegralPlaces.abs_val_form_le ν K b r hp nonarchimedean_sum_le_one_mul lt hK iso hb r1
theorem valuation_eval_var_lt_one {p : ℕ} [Fact p.Prime] (u : IntegralExtensions.bounded_lattice_pairs_of_mem p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem exists_independent_descent : number_field_prime_condition_16 := fun p _ u => by
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := IntegralPlaces.exists_independent_descent u.v.ν u.K u.W u.v.nonarchimedean_sum_le_one_mul (valuation_eval_var_lt_one u) u.hW u.tendsto_of_completion_fixed
    (fun a ha h => (u.derivation_of_leibniz_1.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : IntegralExtensions.InvariantTensorStabilizer, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, lift_compatibility_of_intertwining⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
