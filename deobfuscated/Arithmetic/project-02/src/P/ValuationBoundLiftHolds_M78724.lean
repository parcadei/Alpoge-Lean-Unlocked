module
public import P.LevelLeOfParameterSubset_M89751
import P.JacobianEqLogDerivFirst_M90624

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace valuation_bound_lift

theorem field_point_condition_mono {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : tuple_complexity_condition a g z) : tuple_complexity_condition a g' z := by
  obtain ⟨hb, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hb, hn, s, hs, w, fun l => alg_111 h (hw l), hgen⟩

theorem coordinate_bound_of_height_index {a g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : admissible_pair_indices a P T)
    (h : height_index_condition g P T) : tuple_complexity_condition a g (P.x ∘ T) :=
  ⟨hT.1, hT.2.1, P.M + 1, hT.2.2, P.x, h.2.2.1, P.integral_comparison_eq⟩

end valuation_bound_lift

open valuation_bound_lift w_arith.polynomial_submodule_integrality_condition.valuation_bound_lift in
theorem valuation_bound_lift_holds : LogarithmicHeights_1.valuation_bound_lift := by
  intro h_finite_24 a G G' hG hRb hSt g P T e s t b O u h_mem_2065 hR h_loc_20009 hu hunit
  obtain ⟨h_loc_24806, h_loc_6143, -, he, ht, hb, analytic_polynomial_condition_of_special_linear, hreg⟩ := hR
  obtain ⟨h_arg_13100, h_loc_16021⟩ := hu
  have hT := hG.1
  have height_linear_forms_le : ∀ i, g ≤ G^[i] g := fun i => hT.le_iterate_of_growth i g
  have law := hT.field P.K P.n (P.x ∘ T) h_mem_2065.1 h_mem_2065.2.1
  have am := hT.alg_size_arithmetic ⟨P.K, Fin P.n, P.x ∘ T, h_mem_2065.1.1⟩
  have h_ne_zero_968 : exists_section_derivative_matrix P.aev_100 u ≠ 0 := fun h => h_loc_16021 (by rw [jacobian_eq_log_deriv_first, h, zero_div])
  obtain ⟨hind, D, h_le_2598, hchain⟩ := (h_finite_24 P.K P.n P.aev_100 u).2 h_ne_zero_968
  have h_loc_12675 := (h_finite_24 P.K P.n D u).1 h_le_2598
  obtain ⟨h_arg_6599, trace_bound_of_entry_bounds⟩ := hRb g P.K P.n (P.x ∘ T) u (coordinate_bound_of_height_index h_mem_2065 h_loc_24806) hind h_arg_13100
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (am g b b hb hb).2.2.2.2.2 m hm
  have has_deriv_at_radial_eval : ∀ l i, Alg_102 (G g) (P.x ∘ T) (P.aev_100 l ((P.x ∘ T) i)) := by
    intro l i
    change Alg_102 _ _ (P.aev_100 l (P.x (T i)))
    rw [h_loc_6143 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have blo_104 : Alg_102 (G^[3] g) (P.x ∘ T) (exists_section_derivative_matrix P.aev_100 u) :=
    law.det (G (G g)) (Matrix.of fun i j => P.aev_100 j (u i))
      fun i j => law.deriv (G g) (P.aev_100 j) (u i) (has_deriv_at_radial_eval j) (alg_111 (height_linear_forms_le 1) (h_arg_13100 i))
  have hc : Alg_102 (G^[4] g) (P.x ∘ T) (b * exists_section_derivative_matrix P.aev_100 u ^ e) := by
    have hw : ∀ l, Alg_102 (G^[3] g) (P.x ∘ T) (![b, exists_section_derivative_matrix P.aev_100 u] l) := by
      intro l
      fin_cases l
      · exact alg_111 (height_linear_forms_le 3) hb
      · exact blo_104
    have h_monic_17 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, exists_section_derivative_matrix P.aev_100 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * exists_section_derivative_matrix P.aev_100 u ^ e) =
        aeval ![b, exists_section_derivative_matrix P.aev_100 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[3] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one_1 _ h_monic_17 ?_,
      bounded_monomial_one_1 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.add_le_iterate_succ_of_le_iterate_2 3 g
    omega
  have hcu : Alg_102 (G^[5] g) u (b * exists_section_derivative_matrix P.aev_100 u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (trace_bound_of_entry_bounds (G^[4] g) (height_linear_forms_le 4) _).1 hc
  have h_le_1961 : G g ≤ G^[5] g := hT.maj_100 (i := 1) (by norm_num) le_rfl
  have htu : ∀ j, Alg_102 (G^[5] g) u (t j) := fun j =>
    alg_111 h_le_1961 ((trace_bound_of_entry_bounds g le_rfl (t j)).1 (ht j))
  by_cases h_mem_2233 : ∃ x ∈ O, Alg_102 (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_loc_13692, hxs, j, hxj⟩ := h_mem_2233
    right
    have hxb : Alg_102 (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (trace_bound_of_entry_bounds _ ((height_linear_forms_le 6).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, h_mem_1263, uniform_points_of_torsion_orbit_sum⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ Alg_102 (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, alg_111 (hT.maj_100 (by norm_num) le_rfl) hxb⟩
      · have h_lt_943 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_loc_13692) hx1
        have h1 : Alg_102 (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h_loc_21736 := (am (G^[7] g) x x hxb hxb).2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h_loc_21736
          exact h_loc_21736
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_lt_943, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (am (G^[8] g) 1 x h1 (alg_111 (hT.maj_100 (by norm_num) le_rfl) hxb)).1
    have h_loc_11524 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have h_loc_16857 : exists_section_derivative_matrix P.aev_100 (Function.update u j y) = D j x * exists_section_derivative_matrix P.aev_100 u := by
      rw [hchain (Function.update u j y), h_loc_12675 j y, h_mem_1263]
    have hne_103 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.der_117 u) < O.valuation (P.der_117 (Function.update u j y)) := by
      rw [valuation_derivative_congr P O hunit, valuation_derivative_congr P O h_loc_11524, h_loc_16857, map_mul]
      have hpos : 0 < O.valuation (exists_section_derivative_matrix P.aev_100 u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_ne_zero_968
      simpa using mul_lt_mul_of_pos_right hne_103 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, h_loc_11524, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using alg_111 (hG.le (by norm_num : 9 ≤ 99) le_rfl) uniform_points_of_torsion_orbit_sum
      · simpa [hl] using alg_111 (hG.le (i := 0) (by norm_num) le_rfl) (h_arg_13100 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at h_mem_2233
    by_cases wed_100 : 1 ≤ O.valuation (b * P.der_117 u ^ e)
    · exact Or.inl wed_100
    exfalso
    push_neg at wed_100
    have hvc : O.valuation (b * exists_section_derivative_matrix P.aev_100 u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← valuation_derivative_congr P O hunit, ← map_pow, ← map_mul]
    have hOu : rationals_and_tuple_mem_valuation_subring O u := ⟨h_loc_20009.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', height_ratio_le, h_loc_24513, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * exists_section_derivative_matrix P.aev_100 u ^ e)
      (field_point_condition_mono h_le_1961 h_arg_6599) h_le_2598 hOu (mul_ne_zero analytic_polynomial_condition_of_special_linear (pow_ne_zero _ h_ne_zero_968)) hcu hvc h_mem_2233
    have h_loc_7496 : rationals_and_tuple_mem_valuation_subring O' t := ⟨fun q => by simpa using height_ratio_le.1 q, fun j => (hdom _ (htu j)).1 (h_loc_20009.2 j)⟩
    obtain ⟨u', h_loc_6528, hu'v⟩ := hreg O' height_ratio_le h_loc_7496
    have hc' := (hdom _ hcu).2 hvc
    have h_loc_5792 : O'.valuation (exists_section_derivative_matrix D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (integral_derivation_section O' D h_loc_24513 fun l => (O'.valuation_le_one_iff _).1 (h_loc_6528 l).le)
    have heq : O'.valuation (b * P.der_117 u' ^ e) =
        O'.valuation (b * exists_section_derivative_matrix P.aev_100 u ^ e) * O'.valuation (exists_section_derivative_matrix D u') ^ e := by
      rw [map_mul, map_pow, valuation_derivative_congr P O' h_loc_6528, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.der_117 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_loc_5792 e)) hc'
    exact absurd hu'v (not_le.2 hlt)

end w_arith.LogarithmicHeights_1
