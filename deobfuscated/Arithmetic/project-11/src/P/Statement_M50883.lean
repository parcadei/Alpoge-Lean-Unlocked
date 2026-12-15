import P.FilteredModelLiftOfPowLe_M21481
import P.InvExpGapLe_M17711
import P.SubgradientEstimateOfAntitone_M56745
import P.WeightEqSumCoordinates_M44981
import P.WittConditionUniversalPolynomial_M51462
import P.AddPowOfNilpotent_M23324

namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open IntegerPolynomialMaps _root_.NumberField Module

theorem effective_subspace_condition_holds : effective_subspace_condition_1 :=
  effective_subspace_of_presentation_and_indep (witt_relation_condition_holds (witt_presentation_condition_holds weighted_monic_polynomial_condition_holds))
      (polynomial_circuit_condition_holds pairing_degree_condition_holds)

theorem Statement_2 (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin r → Fin R)
    (arithmetic_parameter_bound_3 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight_1 x))
    (hlt : singleBound_1 r R (finrank ℚ K) n * (1 + listHeight_1 L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight_1 x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight_1 y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight_1 L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := effective_subspace_condition_holds r R _ n hr K rfl L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx
    (by
      rw [Real.rpow_def_of_pos (number_field_ideal_condition_holds_1.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [affineHeight_1]
      field_simp)
    (by
      rw [transfer_derivation_bounds, finite_place_finset_weight, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end ExplicitBounds_1.EffectiveSubspace_1
