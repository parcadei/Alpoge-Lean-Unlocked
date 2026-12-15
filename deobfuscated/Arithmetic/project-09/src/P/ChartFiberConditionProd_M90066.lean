module
public import P.BombieriLangConjecture_M17540

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AbcStatement_1

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.exists_chart_for_parameter_fiber b)}

private lemma chart_fiber_one : P.chart_fiber_condition b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma chart_fiber_mul {y y' : P.K} (h : P.chart_fiber_condition b q y) (h' : P.chart_fiber_condition b q y') :
    P.chart_fiber_condition b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_loc_13130⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.exists_chart_for_parameter_fiber b).mul_mem hsy h_loc_13130
  convert hmem using 1
  push_cast
  ring

private lemma chart_fiber_condition_prod {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.chart_fiber_condition b q (y i)) : P.chart_fiber_condition b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => chart_fiber_mul) chart_fiber_one fun i _ => h i

private lemma exists_chart_representative_same_deriv {z : P.K} (hz : P.chart_fiber_condition b q z) :
    ∃ u, P.chart_height_condition b q u ∧ P.chart_fiber_condition b q u ∧ ∀ j, P.aev_100 j z = P.aev_100 j u := by
  obtain ⟨s, hs, log_height_le_of_size_bound⟩ := hz
  set a : P.exists_chart_for_parameter_fiber b := ⟨s * z, log_height_le_of_size_bound⟩ with h_arg_1638
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have is_unit_of_invertible_change : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have finite_family_of_valuation_bound : (s : P.K) * (z + 1) = ((a + s : P.exists_chart_for_parameter_fiber b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have eva_108 : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.exists_chart_for_parameter_fiber b) = 0 := Subtype.ext (by rw [← finite_family_of_valuation_bound, h0, mul_zero]; rfl)
      exact is_unit_of_invertible_change (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.chart_fiber_condition b q (z + 1) := ⟨s, hs, finite_family_of_valuation_bound ▸ (a + s).2⟩
    have hinv : P.chart_fiber_condition b q (z + 1)⁻¹ := by
      refine ⟨a + s, is_unit_of_invertible_change, ?_⟩
      rw [← finite_family_of_valuation_bound, mul_inv_cancel_right₀ eva_108]
      exact s.2
    refine ⟨z + 1, ⟨eva_108, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have eva_108 : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.chart_fiber_condition b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ eva_108]
      exact s.2
    refine ⟨z, ⟨eva_108, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, log_height_le_of_size_bound⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, log_height_le_of_size_bound⟩
    · rwa [pow_zero, one_mul]

private lemma det_deriv_eq_prod_mul_log_jacobian (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.aev_100 j (u i)).det = (∏ i, u i) * P.der_117 u := by
  rw [Pair.der_117, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem finite_matrix_condition_holds_5 : regular_differential_of_det_expansions := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg has_deriv_at_radial_eval using fun a e i => exists_chart_representative_same_deriv (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => chart_fiber_mul (hc a) (chart_fiber_condition_prod fun e => chart_fiber_condition_prod fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [has_deriv_at_radial_eval]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    det_deriv_eq_prod_mul_log_jacobian (u a e) fun i => (hu a e i).1

end w_arith.V.SchemeSetting_1
