import P.ResidueBasisLifts_M35447

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open Finset

namespace NatFinset_1

variable {A : Type} [CommRing A] (a : Derivation ℤ A A)

theorem iterate_derivation_mul (n : ℕ) (f g : A) :
    a^[n] (f * g) = ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • (a^[weighted_polynomial_degree.1] f * a^[weighted_polynomial_degree.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => a^[i] f * a^[j] g) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

end NatFinset_1

open NatFinset_1 in
theorem valuation_exponent_quotient : intermediate_polynomial_condition_17 := by
  intro A _ _ a
  refine ⟨{ toFun := fun f => PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • a^[n] f
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun f n => ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [Function.iterate_succ_apply, iterate_map_zero]
  · intro f g
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterate_derivation_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    obtain rfl := mem_antidiagonal.1 hij
    simp only [PowerSeries.coeff_mk]
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.cast_add_choose]
    field_simp
  · ext n
    simp [iterate_map_zero]
  · intro f g
    ext n
    simp [iterate_map_add, smul_add]
  · show PowerSeries.coeff n (PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a^[m] f) = _
    exact PowerSeries.coeff_mk _ _

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
