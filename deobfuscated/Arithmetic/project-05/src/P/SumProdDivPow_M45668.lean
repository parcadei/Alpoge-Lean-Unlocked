module
public import P.PoleBoundData_M68380
public import P.DegreeCoeffBoundVariable_M48685
public import P.ValuationCenterOfChart_M30234
public import P.SumSmulDerivationApply_M55886
public import P.LogarithmicJacobianDet_M65147

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6

private theorem sum_prod_div_pow {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem exists_normalized_derivative_coordinates (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (pair_coordinate_1 P (matrix_index_equiv P.M (e, b, i))) = 1 ∧
      ∀ j, P.aev_100 j (pair_coordinate_1 P (matrix_index_equiv P.M (e, b, i))) = P.aev_100 j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [pair_coordinate_ratio]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [matrix_index_eq_one_add_ratio]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem bombieri_lang_height_bound_holds_1 : bombieri_lang_height_bound_6 := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, exh_100⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, pair_coordinate_1 P, quotient_size_of_pair_coordinate P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := exists_center_of_proper_1 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := exists_ratio_jacobian_det_ne_zero P b
  obtain ⟨σ₀, h_ne_zero_819⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.aev_100 j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.aev_100 j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_ne_zero_819 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => exists_normalized_derivative_coordinates P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => matrix_index_equiv P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((pair_coordinate_1 P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.aev_100 j ((pair_coordinate_1 P ∘ I) i) = P.aev_100 j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, determinant_valuation_of_units P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := exh_100 i b q
  rw [← div_div, heq, sum_prod_div_pow]
  refine sum_mem fun a _ =>
    mul_mem (valuation_center_of_chart P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => chart_valuation_of_units_outside_prime P O b hQ hx q hq hj (hw a l i)
  exact determinant_valuation_of_maximal_minor P O b hQ hx σ₀ h_ne_zero_819 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end w_arith.NumberFieldProjectiveHeights
