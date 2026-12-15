import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate
open scoped Classical

namespace FinsuppSubmodule_1

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem weight_single_1 (x : Place_1 k F) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single x (1 : ℤ) : CartierDivisor k F) = 1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_single_index rfl]

theorem degree_nonneg_of_effective {E : CartierDivisor k F} (hE : 0 ≤ E) : 0 ≤ E.finrank_adjoin_le_card_of_galois_labels :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [IsCurveFunctionField k F]

theorem finrank_le_sub_point_add_one (hC : Bou_101) (Φ : Frame k F) (D : CartierDivisor k F) (x : Place_1 k F) :
    finrank k (galois_double_theta_translate k D) ≤ finrank k (galois_double_theta_translate k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.chart_compatibility k F Φ D
  have h2 := hC.chart_compatibility k F Φ (D - Finsupp.single x 1)
  have hd : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (D - Finsupp.single x 1) = D.finrank_adjoin_le_card_of_galois_labels - 1 := by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, weight_single_1]
  have hle : galois_double_theta_translate k (Φ.K - D) ≤ galois_double_theta_translate k (Φ.K - (D - Finsupp.single x 1)) := by
    apply theta_translate_mono (k := k) (F := F) hC.algebraic_extension_condition_1
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.field_algebra_condition_18 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

def Num_100 (C : witt_homogeneous_certificate L F t) (η : ℝ) (E : CartierDivisor Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.finrank_adjoin_le_card_of_galois_labels * η - c ≤ coefficient_bound_of_algebraic_independence C n 0 - coefficient_bound_of_algebraic_independence C n E ∧
    (0 ≤ η → ∀ a ≥ c, subspace_norm_bound (C.ν n) (C.X.R n (-E)) a → subspace_norm_bound (C.ν n) (C.X.R n 0) a)

omit [IsCurveFunctionField Ω F] in
theorem prime_power_window_zero (C : witt_homogeneous_certificate L F t) (η : ℝ) : Num_100 C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels], fun _ _ _ h => by simpa using h⟩⟩

theorem effective_divisor_comparison (hC : Bou_101) (hA : ValuationNormMeanHypotheses) (h_arg_13256 : subspace_and_line_norm_bounds) (hB : TrivialPolynomialReduction L t)
    (C : witt_homogeneous_certificate L F t) (h_ne_zero_1238 : ∀ n ≥ (2 : ℤ), is_bounded_subspace (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : CartierDivisor Ω F} (hE : 0 ≤ E) (x : Place_1 Ω F)
    (module_condition_of_valuation_and_aut : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ coefficient_bound_of_algebraic_independence C n E - coefficient_bound_of_algebraic_independence C n (E + Finsupp.single x 1))
    (hg : Num_100 C η E) : Num_100 C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, hle_121⟩ := hg
  obtain ⟨c', n₁, hs⟩ := module_condition_of_valuation_and_aut
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have form_nonneg_of_mem : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ form_nonneg_of_mem
  obtain ⟨ist_101, ite_101⟩ := hle_121 n form_nonneg_of_mem
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have h_loc_6109 : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have exists_weighted_homogeneous_monic_relation : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (E + Finsupp.single x 1) = E.finrank_adjoin_le_card_of_galois_labels + 1 := by
    rw [CartierDivisor.support_partial_degree_add, weight_single_1]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => ite_101 hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [exists_weighted_homogeneous_monic_relation]
    push_cast
    nlinarith
  ·
    set D : CartierDivisor Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = galois_double_theta_translate Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = galois_double_theta_translate Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : galois_double_theta_translate Ω (D - Finsupp.single x 1) ≤ galois_double_theta_translate Ω D := by
      apply theta_translate_mono (k := Ω) (F := F) hC.algebraic_extension_condition_1
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have h_le_5681 : galois_double_theta_translate Ω D ≤ C.X.R n 0 := by
      apply theta_translate_mono (k := Ω) (F := F) hC.algebraic_extension_condition_1
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := finrank_le_sub_point_add_one hC C.X D x
    have hfin : FiniteDimensional Ω (galois_double_theta_translate Ω D) := hC.field_algebra_condition_18 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (galois_double_theta_translate Ω (D - Finsupp.single x 1)) = finrank Ω (galois_double_theta_translate Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have valuation_test_element := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (h_ne_zero_1238 n hn2) h_le_5681
      refine (h_arg_13256 L Ω t hB F (C.ν n) _ a valuation_test_element).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ coefficient_bound_of_algebraic_independence C n E - coefficient_bound_of_algebraic_independence C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : coefficient_bound_of_algebraic_independence C n E = weighted_subspace_height (C.ν n) (galois_double_theta_translate Ω D) := rfl
      have e2 : coefficient_bound_of_algebraic_independence C n (E + Finsupp.single x 1) = weighted_subspace_height (C.ν n) (galois_double_theta_translate Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem embedding_value_le_rank_bound {k F : Type} [Field k] [Field F] [Algebra k F] {E : CartierDivisor k F} (hE : 0 ≤ E)
    (x : Place_1 k F) : E x ≤ E.finrank_adjoin_le_card_of_galois_labels := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact degree_nonneg_of_effective hE

theorem curve_function_field_subspace_bound {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    {t : Ω} (hC : Bou_101) (hA : ValuationNormMeanHypotheses) (h_arg_13256 : subspace_and_line_norm_bounds) (hB : TrivialPolynomialReduction L t) (C : witt_homogeneous_certificate L F t)
    (h_ne_zero_1238 : ∀ n ≥ (2 : ℤ), is_bounded_subspace (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, place_weight_condition_1 C x h → η ≤ h)
    (h_loc_20581 : ∀ x, ∃ h, place_weight_condition_1 C x h)
    (h_loc_22387 : ∀ x h, place_weight_condition_1 C x h → ∀ E ≥ (0 : CartierDivisor Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ coefficient_bound_of_algebraic_independence C n E - coefficient_bound_of_algebraic_independence C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : CartierDivisor Ω F), Num_100 C η E := by
  suffices H : ∀ m : ℕ, ∀ E : CartierDivisor Ω F, 0 ≤ E → E.finrank_adjoin_le_card_of_galois_labels = m → Num_100 C η E by
    intro E hE
    exact H E.finrank_adjoin_le_card_of_galois_labels.toNat E hE (by have := degree_nonneg_of_effective hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := embedding_value_le_rank_bound hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact prime_power_window_zero C η
  | succ m ih =>
    intro E hE hd
    have eva_108 : E ≠ 0 := by
      rintro rfl
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr eva_108
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have h_loc_16118 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (E - Finsupp.single x 1) = m := by
      rw [CartierDivisor.total_degree_aeval_le_of_affine_1, weight_single_1, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := h_loc_20581 x
    have := effective_divisor_comparison hC hA h_arg_13256 hB C h_ne_zero_1238 (hη x h hh) h_loc_16118 x (h_loc_22387 x h hh _ h_loc_16118) (ih _ h_loc_16118 hd₀)
    rwa [sub_add_cancel] at this

end FinsuppSubmodule_1

theorem parametrization_coordinate : complex_period_predicate := by
  intro hC hA h_ne_zero_1238 h_arg_13256 h_loc_20581 h_loc_22387 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := FinsuppSubmodule_1.curve_function_field_subspace_bound hC hA h_arg_13256 hB C (fun n hn => (h_ne_zero_1238 L Ω F t hB hg C n hn).1) hη
    (h_loc_20581 L Ω F t hB hg C) (h_loc_22387 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end w_arith.IntermediateFieldIndependence_2.Height
