import P.SubmoduleLimitModel_M79422
namespace w_arith.EffectiveForm_1.FiniteGenerators
open IntermediateFieldIndependence_2
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem valuation_index_zero_1 (P : Place_1 ℂ K) : P.valuation_index 0 = 0 := by
  unfold Place_1.valuation_index
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem valuation_eq_exp_neg_order (P : Place_1 ℂ K) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  rw [if_pos P.R.zero_mem, valuation_index_zero_1, Nat.cast_zero]

theorem neighborhood_condition_prod (L : Bou_101) (P : Place_1 ℂ K) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  simpa using L.field_algebra_condition ℂ K P 1 one_ne_zero

theorem valuation_exponent_mul (L : Bou_101) (P : Place_1 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (f * g) = P.valuation_pow_degree_le_of_total_degree_le f + P.valuation_pow_degree_le_of_total_degree_le g := L.intermediate_field_polynomial_condition_holds_6 ℂ K P f g hf hg

theorem valuation_exponent_inv_3 (L : Bou_101) (P : Place_1 ℂ K) {f : K} (hf : f ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le f⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le f := by
  have := L.intermediate_field_polynomial_condition_holds_6 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, neighborhood_condition_prod L] at this
  omega

theorem ord_div (L : Bou_101) (P : Place_1 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (f / g) = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le g := by
  rw [div_eq_mul_inv, valuation_exponent_mul L P hf (inv_ne_zero hg), valuation_exponent_inv_3 L P hg]
  omega

theorem valuation_exponent_pow (L : Bou_101) (P : Place_1 ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.valuation_pow_degree_le_of_total_degree_le (f ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le f := by
  induction m with
  | zero => simp [neighborhood_condition_prod L]
  | succ m ih =>
    rw [pow_succ, valuation_exponent_mul L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem valuation_exponent_zpow_1 (L : Bou_101) (P : Place_1 ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.valuation_pow_degree_le_of_total_degree_le (f ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, valuation_exponent_pow L P hf]
  · rw [zpow_neg, zpow_natCast, valuation_exponent_inv_3 L P (pow_ne_zero _ hf), valuation_exponent_pow L P hf]
    ring

theorem order_constant_eq_zero (L : Bou_101) (P : Place_1 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le (algebraMap ℂ K c) = 0 := L.field_algebra_condition ℂ K P c hc

theorem valuation_neg (L : Bou_101) (P : Place_1 ℂ K) {f : K} (hf : f ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (-f) = P.valuation_pow_degree_le_of_total_degree_le f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.intermediate_field_polynomial_condition_holds_6 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.field_algebra_condition ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem domain_condition_iff_valuation_le (P : Place_1 ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.finrank_le_sum_local_contributions n f ↔ n ≤ P.valuation_pow_degree_le_of_total_degree_le f := by
  simp [Place_1.finrank_le_sum_local_contributions, hf]

theorem local_rank_bound_of_over (P : Place_1 ℂ K) (n : ℤ) : P.finrank_le_sum_local_contributions n 0 := Or.inl rfl

theorem local_bound_neg (L : Bou_101) (P : Place_1 ℂ K) {n : ℤ} {f : K} (h : P.finrank_le_sum_local_contributions n f) : P.finrank_le_sum_local_contributions n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [domain_condition_iff_valuation_le P hf] at h
    rw [domain_condition_iff_valuation_le P (neg_ne_zero.2 hf), valuation_neg L P hf]
    exact h

theorem local_contribution_add (L : Bou_101) (P : Place_1 ℂ K) {n : ℤ} {f g : K} (hf : P.finrank_le_sum_local_contributions n f) (hg : P.finrank_le_sum_local_contributions n g) :
    P.finrank_le_sum_local_contributions n (f + g) := L.to_add_valuation_1 ℂ K P n f g hf hg

theorem local_bound_sub (L : Bou_101) (P : Place_1 ℂ K) {n : ℤ} {f g : K} (hf : P.finrank_le_sum_local_contributions n f) (hg : P.finrank_le_sum_local_contributions n g) :
    P.finrank_le_sum_local_contributions n (f - g) := by
  rw [sub_eq_add_neg]
  exact local_contribution_add L P hf (local_bound_neg L P hg)

theorem place_order_antitone (P : Place_1 ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.finrank_le_sum_local_contributions m f) : P.finrank_le_sum_local_contributions n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem not_positive_order_of_constant (L : Bou_101) (P : Place_1 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.finrank_le_sum_local_contributions 1 (algebraMap ℂ K c) := by
  rw [domain_condition_iff_valuation_le P ((map_ne_zero (algebraMap ℂ K)).2 hc), order_constant_eq_zero L P hc]
  omega

theorem ne_zero_of_order_one_2 (P : Place_1 ℂ K) {t : K} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) : t ≠ 0 := by
  rintro rfl
  rw [valuation_eq_exp_neg_order] at ht
  omega

theorem valuation_section_criterion (L : Bou_101) (P : Place_1 ℂ K) {t : K} (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, valuation_eq_exp_neg_order] at ht
    omega
  · rw [order_constant_eq_zero L P c0] at ht
    omega

end w_arith.EffectiveForm_1.FiniteGenerators
