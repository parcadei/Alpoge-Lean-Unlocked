import P.IsDedekindOrder_M64888
import P.CoeffNatAbsSumEqOfSupportSubset_M68163
import P.PrimeSpecializationOfUniformizer_M30078

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

namespace exists_smooth_cover

open mv_polynomial_abs_value

lemma prime_specialization_of_uniformizer (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, primrec_homogeneous_vanishing_bound q' ≤ primrec_homogeneous_vanishing_bound q * N.factorial) ∧
      ∀ b : Fin n → base_field, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ prime_factors_at_chart b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq exists_weighted_homogeneous_monic_relation
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, primrec_homogeneous_vanishing_bound q' ≤ primrec_homogeneous_vanishing_bound q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → base_field, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ prime_factors_at_chart b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := total_degree_pderiv_add_one_le_2 q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [PolynomialSpecialization_1.homogeneous_vanishing_bound_eq, PolynomialSpecialization_1.homogeneous_vanishing_bound_eq, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((PolynomialSpecialization_1.coeff_norm_pderiv_le i q).trans (Nat.mul_le_mul_left _ exists_weighted_homogeneous_monic_relation.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
    by_cases hg : prime_factors_at_chart b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := eq_const_of_pderiv_eq_zero q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end exists_smooth_cover

theorem number_field_mv_polynomial_relation : exists_smooth_cover :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    exists_smooth_cover.prime_specialization_of_uniformizer (primrec_homogeneous_vanishing_bound q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end w_arith.EffectiveForm_1
