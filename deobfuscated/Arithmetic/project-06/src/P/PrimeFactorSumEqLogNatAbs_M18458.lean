import P.NumberFieldMeasureHypothesis_M92620

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1

namespace measure_prime_ideal_bound

theorem prime_log_valuation_sum (n : ℕ) :
    Real.log n = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padic_val_int_eq_nat_abs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem prime_factor_sum_eq_log_nat_abs {z : ℤ} (hz : z ≠ 0) : derivation_finset_prod z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [derivation_finset_prod, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end measure_prime_ideal_bound

open measure_prime_ideal_bound in
theorem finite_prime_weight : measure_prime_ideal_bound := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have exh_100 : log_residue_norm a = ∑ ℓ ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [log_residue_norm, prime_factor_sum_eq_log_nat_abs hz, prime_log_valuation_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padic_val_int_eq_nat_abs, mul_div_assoc]
  refine ⟨exh_100, ?_⟩
  rw [prime_integral_weight, exh_100]
  by_cases hq : q ∈ number_field_zeta_condition.ResidueDerivationData.ultrametric_theta_torsion_criterion (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have wed_100 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padic_val_int_eq_nat_abs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, wed_100]
    simp

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
