import P.FgAdjoinAndIsTranscendenceBasis_M04482
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialSubfield
open MvPolynomial IntermediateFieldIndependence_2 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem order_nonneg_of_order_pos (P : Place_1 ℂ K) {a : K} (h : P.finrank_le_sum_local_contributions 1 a) : P.finrank_le_sum_local_contributions 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem constant_order_nonneg (hC : Bou_101) [IsCurveFunctionField ℂ K] (P : Place_1 ℂ K) (c : ℂ) :
    P.finrank_le_sum_local_contributions 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.field_algebra_condition ℂ K P c hc]

theorem aeval_sub_constant_order_pos (hC : Bou_101) [IsCurveFunctionField ℂ K] (P : Place_1 ℂ K) {u v : K} (hu : P.finrank_le_sum_local_contributions 1 u)
    (wed_100 : P.finrank_le_sum_local_contributions 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.finrank_le_sum_local_contributions 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.to_add_valuation_1 ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.finrank_le_sum_local_contributions 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.finrank_le_sum_local_contributions 0 (aeval ![u, v] p) := by
      have := hC.to_add_valuation_1 ℂ K P 0 _ _ (order_nonneg_of_order_pos P hp) (constant_order_nonneg hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.intermediate_field_polynomial_condition_holds_6 ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem mem_maximal_ideal_of_order_pos (P : Place_1 ℂ K) {b : K} (hb : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le at hb
  split_ifs at hb with h_mem_1178
  · refine ⟨h_mem_1178, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have eva_108 : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have noe_100 : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem eva_108 noe_100
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem constant_not_mem_maximal_ideal (P : Place_1 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.coefficient_map_eq c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.coefficient_map_eq _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem local_contribution_of_mem_maximal_ideal (hC : Bou_101) [IsCurveFunctionField ℂ K] (P : Place_1 ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.finrank_le_sum_local_contributions 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.field_extension_condition_31 ℂ K P w ((hC.field_algebra_condition_4 ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply constant_not_mem_maximal_ideal P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, dedekind_bound_of_eliminant⟩ := mem_maximal_ideal_of_order_pos P h1
    apply constant_not_mem_maximal_ideal P hc
    have := (maximalIdeal P.R).sub_mem hm dedekind_bound_of_eliminant
    convert this using 1
    ext; simp

theorem constant_eq_zero_of_relation (hC : Bou_101) [IsCurveFunctionField ℂ K] {u v : K} (P : Place_1 ℂ K) (hu : P.finrank_le_sum_local_contributions 1 u)
    (wed_100 : P.finrank_le_sum_local_contributions 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0) : y (0, 0) = 0 := by
  have := aeval_sub_constant_order_pos hC P hu wed_100 (cont_diff_and_polynomial_of_linear_generators D y)
  rw [h, constantCoeff_eq, coeff_truncated_bivariate] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.field_algebra_condition ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end w_arith.EffectiveForm_1.PolynomialSubfield
