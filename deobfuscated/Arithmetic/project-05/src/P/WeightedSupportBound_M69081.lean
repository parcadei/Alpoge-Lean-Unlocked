module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.RationalValues_1

open Polynomial IntermediateField

namespace polynomial_pairing_uniqueness_condition

namespace PadicPointProximity

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)

theorem aeval_mem_of_integral_coeffs (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t : Ω} (ht : t ∈ O) (p : K[X]) :
    aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine O.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hK _) (pow_mem ht _)

theorem iterated_aeval_eq_sum (t w : Ω) (R : K[X][X]) :
    aevalAeval t w R = ∑ i ∈ R.support, aeval t (R.coeff i) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [map_sum]

theorem aeval_specialization_zero_eq_sum (w : Ω) (R : K[X][X]) :
    aeval w (R.map (evalRingHom 0)) =
      ∑ i ∈ R.support, algebraMap K Ω ((R.coeff i).eval 0) * w ^ i := by
  conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
  simp [Polynomial.map_sum, map_sum]

theorem map_eval_zero_ne_zero {R : K[X][X]} (hR : ¬ C X ∣ R) : R.map (evalRingHom 0) ≠ 0 := by
  intro h
  apply hR
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have := congrArg (fun p => p.coeff i) h
  simpa using this

theorem valuation_specialization_error_lt_one (hK : ∀ c : K, algebraMap K Ω c ∈ O) {t w : Ω}
    (ht : O.valuation t < 1) (hw : w ∈ O) (R : K[X][X]) :
    O.valuation (aevalAeval t w R - aeval w (R.map (evalRingHom 0))) < 1 := by
  have h_mem_1748 : t ∈ O := (O.valuation_le_one_iff t).mp ht.le
  rw [iterated_aeval_eq_sum, aeval_specialization_zero_eq_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := R.coeff i)
  have key : aeval t (R.coeff i) - algebraMap K Ω ((R.coeff i).eval 0) = t * aeval t r := by
    rw [← coeff_zero_eq_eval_zero, ← aeval_C, ← map_sub, hr, map_mul, aeval_X]
  rw [← sub_mul, key, mul_assoc, map_mul]
  have hy : aeval t r * w ^ i ∈ O := mul_mem (aeval_mem_of_integral_coeffs O hK h_mem_1748 r) (pow_mem hw i)
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hy)).trans_lt ht

end PadicPointProximity

theorem weighted_support_bound {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hK : ∀ c : K, algebraMap K Ω c ∈ O) (t w : Ω) (ht : O.valuation t < 1)
    (hw : w ∈ O) (R : K[X][X]) (hR : ¬ C X ∣ R) (h : aevalAeval t w R = 0) :
    ∃ γ : Ω, IsAlgebraic K γ ∧ O.valuation (w - γ) < 1 := by
  set P := R.map (evalRingHom 0)
  have hP : P ≠ 0 := PadicPointProximity.map_eval_zero_ne_zero hR
  have com_102 : O.valuation (aeval w P) < 1 := by
    have := PadicPointProximity.valuation_specialization_error_lt_one O hK ht hw R
    rwa [h, zero_sub, Valuation.map_neg] at this
  set Q := P.map (algebraMap K Ω) with h_loc_22225
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hP
  have hsplit : C Q.leadingCoeff * (Q.roots.map fun γ => X - C γ).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : Q.leadingCoeff = algebraMap K Ω P.leadingCoeff := leadingCoeff_map _
  have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have heval : aeval w P = algebraMap K Ω P.leadingCoeff * (Q.roots.map fun γ => w - γ).prod := by
    rw [← eval_map_algebraMap, ← h_loc_22225, ← hlc]
    conv_lhs => rw [← hsplit]
    simp [eval_multiset_prod]
  have height_bound_prod : O.valuation (Q.roots.map fun γ => w - γ).prod < 1 := by
    have hinv : algebraMap K Ω P.leadingCoeff⁻¹ ∈ O := hK _
    have e : (Q.roots.map fun γ => w - γ).prod =
        algebraMap K Ω P.leadingCoeff⁻¹ * aeval w P := by
      rw [heval, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h_ne_zero_311, map_one, one_mul]
    rw [e, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr hinv)).trans_lt com_102
  by_contra hcon
  push Not at hcon
  refine height_bound_prod.not_ge ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun x hx => ?_
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
  refine hcon γ ?_
  refine ⟨P, hP, ?_⟩
  have := (mem_roots hQ).mp hγ
  rwa [IsRoot, h_loc_22225, eval_map_algebraMap] at this

end polynomial_pairing_uniqueness_condition

end w_arith.Deduction_1.RationalValues_1
