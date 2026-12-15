import P.NumberFieldMeasureHypothesis_M92620

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace prime_degree_reduction

theorem log_weighted_cauchy_schwarz (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end prime_degree_reduction

open prime_degree_reduction in
theorem reduce_prime_degree : prime_degree_reduction := by
  intro sup inf lower valuation_implication h_arg_7079 A q a U U' V ha hU hU'
  classical
  set s := (number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := h_arg_7079 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.prime_pair_weight_2 q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a W W' := fun W W' => by
    simp only [PrimeLocalModels.prime_pair_weight_2, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_weighted_cauchy_schwarz s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact log_weighted_cauchy_schwarz s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have h_loc_13610 := (valuation_implication A.F q a ha).2
    have key : prime_integral_weight q a * Con_101.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_submodule_distance ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.prime_local_discrepancy ℓ U U' := by
      rw [h_loc_13610, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
