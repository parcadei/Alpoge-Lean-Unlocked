module

public import P.AckermannIntermediateFieldBound_M60054

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open IsDedekindDomain NumberField Polynomial

theorem exists_bound_for_finite_places (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, genus_bound_outside_places F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem polynomial_field_condition_two_thirds : bounded_field_element_condition 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem serre_uniformity_of_height_one_bound {m : ℕ → ℕ → ℕ} (h : multiplicity_bound_condition_1 m) :
    finite_j_invariants_of_nonsurjective_mod_prime := fun F _ _ S => by
  obtain ⟨g, hg⟩ := exists_bound_for_finite_places F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end Corollaries_1.WeierstrassArithmetic_3
