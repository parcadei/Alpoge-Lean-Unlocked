module

public import P.EqOfSquareCornerBounds_M47320
public import P.PrimeResidueMatrixCondition_M77714
public import P.PrimeResidueConditionHolds_M22184
public import P.SwapEqZeroIff_M70259
public import P.MatrixBoundsOfEntrywiseApprox_M90571
public import P.StalkResidueOfSubMemMaximalIdeal_M82739
public import P.PrimeResidueConditionIsValid_M80102
public import P.ResidueSubgroupConditionHolds_M52537
public import P.PrimeModularProperty_M49552
public import P.PrimeModularConditionHolds_M38730
public import P.ModularCompatibilityHolds_M65019

@[expose] public section

namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds

theorem even_theta_residue_matrix : even_theta_bound_1 fun S U lam m => ∃ ξ, local_index_and_sum_pullback S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.meromorphic_data; omega
  have lines : equivariant_prime_family_principle fun X => Nonempty (CongruenceLineFamily X) := fun p _ m Ω κ X h =>
    prime_residue_condition_is_valid prime_residue_condition_valid prime_residue_matrix_condition prime_residue_condition_holds_11 p m Ω κ X h
      (prime_residue_condition_holds_9 prime_residue_condition_valid p m Ω κ X h (auxiliary_ideal_hypothesis_holds p m Ω κ X h) (prime_integer_condition_holds p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := prime_modular_property prime_residue_condition_valid residue_subgroup_condition_holds lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, modular_compatibility_holds prime_residue_condition_valid p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (prime_modular_condition_holds prime_residue_matrix_condition prime_residue_condition_holds_11 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3
