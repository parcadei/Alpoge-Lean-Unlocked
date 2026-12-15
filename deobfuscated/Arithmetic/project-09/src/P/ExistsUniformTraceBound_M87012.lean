import P.MapPolynomialSubstitution_M50668

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1 Module AbcStatement_1

theorem polynomial_ne_zero_of_eval_ne_zero (hL : bombieri_lang_height_bound_2) {K : Type} [CommRing K] (Q : Sea_100) (a : K) (y : ℕ → K)
    (h1 : (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition a y) ≠ 0) : Q.val (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = bound_of_adjoint_spectral_condition a y := by
    funext i
    cases i <;> simp [w]
  have hd := derivation_val_eq_sum_of_vanish_off_finset hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.derivation_complexity_bound 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := val_map_ring_hom ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.derivation_complexity_bound 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem chart_condition_of_mem (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)) {y : P.K}
    (h : y ∈ P.exists_chart_for_parameter_fiber b) : P.chart_fiber_condition b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : The_100} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (wed_100 : c.theta_value_entry_nonvanishing N T η) (hT : ∀ i ∈ T, i < N)

include wed_100 in
theorem coeff_nat_abs_sum_eq_of_support_subset : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := coefficient_list_length_pos wed_100
  omega

abbrev exi_114 (δ : Basis (Fin T.length) (exists_bounded_conjugate_fields c N T η) (Derivation ℚ (exists_bounded_conjugate_fields c N T η) (exists_bounded_conjugate_fields c N T η))) : Pair where
  K := exists_bounded_conjugate_fields c N T η
  M := c.2.1.length - 1
  x j := scalar_tower_polynomial_comparison c N T η j
  x_zero := by
    show scalar_tower_polynomial_comparison c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext wed_100.2.1
  x_ne b h := (wed_100.2.2.2.1 b (by have := b.2; have := coefficient_list_length_pos wed_100; omega)).1 (congrArg Subtype.val h)
  integral_comparison_eq := adjoin_tower_generators_eq_top c N T η (coeff_nat_abs_sum_eq_of_support_subset wed_100)
  n := T.length
  aev_100 := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (exists_bounded_conjugate_fields c N T η) (Derivation ℚ (exists_bounded_conjugate_fields c N T η) (exists_bounded_conjugate_fields c N T η)))
  (hδ : ∀ l a, δ l (conjugate_field_at wed_100 hT a) = if l = a then 1 else 0)

theorem parameter_mem_chart (b : Fin ((exi_114 wed_100 δ).M + 1)) (j : ℕ) :
    scalar_tower_polynomial_comparison c N T η j / scalar_tower_polynomial_comparison c N T η b ∈ (exi_114 wed_100 δ).exists_chart_for_parameter_fiber b := by
  by_cases h : j < (exi_114 wed_100 δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [comparison_zero_of_length_le c N T η (by have := coefficient_list_length_pos wed_100; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem regular_differential_coordinate (hL : bombieri_lang_height_bound_2) (h_le_8086 : regular_differential_of_det_expansions) {i : ℕ} (hi : i < T.length + 1) :
    (exi_114 wed_100 δ).is_regular_differential c.2.2.2.1 0 (conjugate_field_witness c N T η i) := by
  apply h_le_8086
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := coefficient_list_length_pos wed_100
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : exists_bounded_conjugate_fields c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => scalar_tower_polynomial_comparison c N T η j / scalar_tower_polynomial_comparison c N T η b),
    fun a k l => scalar_tower_polynomial_comparison c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      scalar_tower_polynomial_comparison c N T η b, fun a => chart_condition_of_mem _ _ _ ?_, fun a k l => chart_condition_of_mem _ _ _ ?_,
    coefficient_eq_sum_terms wed_100 hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (aeval_aeval_mem_subring _ _ (fun j => parameter_mem_chart wed_100 δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : exists_bounded_conjugate_fields c N T η)⁻¹ =
        algebraMap ℚ (exists_bounded_conjugate_fields c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact parameter_mem_chart wed_100 δ b _

end w_arith.SearchHeights_1.generator_valuation_comparison_condition

