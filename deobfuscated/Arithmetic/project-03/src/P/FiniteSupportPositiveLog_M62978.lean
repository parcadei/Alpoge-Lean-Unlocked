module
public import P.UnivariatePolynomialCondition_M30230
public import P.FinprodLeOne_M04040
public import P.LogHeightLeSumLogHeight_M49236
public import P.AbsoluteValueConditionHolds_M78025
public import P.OneLeMaximalWeight_M50014
public import P.FinsumFiniteLogPosNatEqZero_M03933

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
open Polynomial NumberField Height Module Real

namespace univariate_polynomial_condition

variable {F : Type} [Field F] [NumberField F]

theorem log_norm_le_pos_log (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases w_arith.V.ArithmeticReduction.pos_log_eq_zero_or_ge_log_norm w_arith.V.ArithmeticReduction.absolute_value_condition_holds_6 w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem log_norm_le_log_pos_add_inv (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := log_norm_le_pos_log w h2
    linarith [posLog_nonneg (x := w x)]
  · have := log_norm_le_pos_log w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem abs_sum_le_one (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem maximal_minor_bound_1 (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((polynomial_of_coefficients b).coeff i) ≤ 1 := by
  rw [polynomial_of_coefficients, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (abs_sum_le_one w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem generic_bounded_poly_monic (M : ℕ) : (generic_bounded_poly M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem degree_generic_bounded_poly (M : ℕ) : (generic_bounded_poly M).natDegree = M := by
  rw [generic_bounded_poly, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem generic_bounded_poly_specialize {M : ℕ} (b : Fin M → F) : (generic_bounded_poly M).map (coordinate_eval_hom_1 b) = polynomial_of_coefficients b := by
  simp [generic_bounded_poly, polynomial_of_coefficients, Polynomial.map_sum, coordinate_eval_hom_1]

theorem specialize_generic_derivative {M : ℕ} (b : Fin M → F) :
    resultant (polynomial_of_coefficients b) (derivative (polynomial_of_coefficients b)) = coordinate_eval_hom_1 b (generic_poly_derivative_resultant M) := by
  have exists_weighted_homogeneous_monic_relation : (polynomial_of_coefficients b).natDegree = (generic_bounded_poly M).natDegree := by
    rw [← generic_bounded_poly_specialize b, (generic_bounded_poly_monic M).natDegree_map]
  have h_le_2070 : (derivative (polynomial_of_coefficients b)).natDegree = (derivative (generic_bounded_poly M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, exists_weighted_homogeneous_monic_relation]
  rw [generic_poly_derivative_resultant, ← resultant_map_map (φ := coordinate_eval_hom_1 b), ← derivative_map, generic_bounded_poly_specialize, exists_weighted_homogeneous_monic_relation, h_le_2070]

theorem exists_specialization_height_bound {M : ℕ} (p : coordinate_index M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (coordinate_eval_hom_1 b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := w_arith.V.Bounded_1.number_field_polynomial_property_29 (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![coordinate_eval_hom_1 b p, 1] := by
    ext j; fin_cases j <;> simp [coordinate_eval_hom_1, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (w_arith.V.Bounded_1.log_height_le_sum_log_height _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem finite_support_positive_log (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem sum_finite_pos_log_le_height_2 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem finsum_log_pos_inv_le_height (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using sum_finite_pos_log_le_height_2 x⁻¹

end univariate_polynomial_condition

theorem univariate_polynomial_condition_holds : univariate_polynomial_condition := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := univariate_polynomial_condition.exists_specialization_height_bound (generic_poly_derivative_resultant M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have log_height_nat_cast_le_finrank_mul : (polynomial_of_coefficients b).natDegree = M := by
    rw [← univariate_polynomial_condition.generic_bounded_poly_specialize b, (univariate_polynomial_condition.generic_bounded_poly_monic M).natDegree_map,
      univariate_polynomial_condition.degree_generic_bounded_poly]
  have hΔ : resultant (polynomial_of_coefficients b) (derivative (polynomial_of_coefficients b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have form_nonneg_of_mem : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (polynomial_of_coefficients b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [log_height_nat_cast_le_finrank_mul]
    exact_mod_cast form_nonneg_of_mem.ne'
  set Δ := resultant (polynomial_of_coefficients b) (derivative (polynomial_of_coefficients b)) with h_loc_24320
  set K : F := ((N * (polynomial_of_coefficients b).natDegree.factorial : ℕ) : F) with h_loc_10744
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with h_arg_11927
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [h_arg_11927]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if PointTransferHypotheses N (polynomial_of_coefficients b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with hlo_168
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have projection_eq_of_bracket_eq_zero := posLog_nonneg (x := w K)
    have transpose_mul_form_eq_form_mul := posLog_nonneg (x := w K⁻¹)
    simp only [h_arg_11927]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => hlo_168 ⟨univariate_polynomial_condition.maximal_minor_bound_1 w b hb, hd, hk⟩
        have := univariate_polynomial_condition.log_norm_le_log_pos_add_inv w hK hk
        linarith
      · have := univariate_polynomial_condition.log_norm_le_log_pos_add_inv w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := univariate_polynomial_condition.log_norm_le_pos_log w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    univariate_polynomial_condition.finite_support_positive_log
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have h_finite_45 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have complex_function_space : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have h_finite_5 : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add h_finite_45
  have h_finite_119 : Function.HasFiniteSupport g := h_finite_5.add complex_function_space
  have h_loc_6095 : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if PointTransferHypotheses N (polynomial_of_coefficients b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset h_finite_119 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if PointTransferHypotheses N (polynomial_of_coefficients b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [h_arg_11927]
    rw [finsum_add_distrib h_finite_5 complex_function_space, finsum_add_distrib fb h_finite_45, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => univariate_polynomial_condition.sum_finite_pos_log_le_height_2 (b j)
  have hD1 := univariate_polynomial_condition.sum_finite_pos_log_le_height_2 Δ
  have analytic_norm_bound_eq := univariate_polynomial_condition.finsum_log_pos_inv_le_height Δ
  have hK1 := univariate_polynomial_condition.sum_finite_pos_log_le_height_2 K
  have hK2 := univariate_polynomial_condition.finsum_log_pos_inv_le_height K
  have h_diff_29 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [h_loc_24320, univariate_polynomial_condition.specialize_generic_derivative]
    exact hc F b
  have h_loc_9711 : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [h_loc_10744, log_height_nat_cast_le_finrank_mul]
    exact w_arith.IntegralWeierstrassModels_2.number_field_height_formula F _ form_nonneg_of_mem
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum h_loc_6095 h_finite_119 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
