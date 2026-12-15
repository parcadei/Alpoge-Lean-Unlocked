import P.InseparableResidueComparison_M45289
import P.ExistsUniversalSupportPolynomial_M02978

set_option autoImplicit false
namespace ProjectiveVarieties_1.E
theorem field_condition_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → matrix_annihilator_diagonal_nilpotent_split → dedekind_extension_hypothesis_3 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.primitive_recursive f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    polynomial_derivative_bound.exists_quartic_duplication_matrix o.toRadicalModuleHypotheses o.field_valuation_condition o.integral_valuation_condition_7 hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (polynomial_derivative_bound.exists_exponential_counting_parameters l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end ProjectiveVarieties_1.E
