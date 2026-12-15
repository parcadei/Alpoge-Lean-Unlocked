import P.EqOfPowEqNonzero_M54277

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem dyadic_strict_pair_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : ExtValProp.Com_101 D b) (hei_103 : w (b 0) < w (b 1))
    (h_loc_5483 : w (b 0) < w (b 3)) (int_109 : ExtValProp.value_group_condition D w δ b X) (hL : w 2 * ExtValProp.derivation_embedding_entry D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := int_109
  have is_compatible_lie_extension : 0 < n746359 w b := zero_lt_iff.2 (coordinate_sup_ne_zero w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hei_103 zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : ExtValProp.e721402 w b = w (b 1) / n746359 w b := by rw [ExtValProp.e721402, max_eq_right hei_103.le]
  have hnb : ExtValProp.o097893 w b = ExtValProp.e721402 w b ^ 8 := by rw [ExtValProp.o097893, ExtValProp.loc_100, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → n746359 w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_sup w b
    rw [← hk]
    fin_cases k
    exacts [hei_103.trans a1, a1, a2, a3]
  obtain ⟨rfl, FreeGradedGenerators⟩ : σ = false ∧ ExtValProp.e721402 w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : ExtValProp.measure_regular_on D w δ b := hR
      rw [ExtValProp.measure_regular_on, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : ExtValProp.measure_regular_on D w δ (exi_116 b) := hR
      by_cases z : ExtValProp.e721402 w (exi_116 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / n746359 w (exi_116 b) < 1 := z
        rw [tuple_max_swap_pairs, div_lt_one₀ is_compatible_lie_extension, max_lt_iff] at z'
        have := octic_sum_sub_lt w (h_loc_5483.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (valuation_lt_of_eighth_pow_lt w this) z'.1 z'.2).false
      · rw [ExtValProp.measure_regular_on, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / n746359 w (exi_116 (exi_116 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / n746359 w (exi_116 b) ^ 8 < 1 := hR'.2.1
        rw [tuple_max_swap_pairs, tuple_max_swap_pairs, max_eq_right hei_103.le] at a1
        rw [tuple_max_swap_pairs, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : ExtValProp.distinguished_value_1 D w δ b = X ^ 2 := hz
  replace hn : ExtValProp.valuation_threshold D w δ b ≤ w 2 * X := hn
  have evr_100 : w (b 1) < n746359 w b := by rwa [hem, div_lt_one₀ is_compatible_lie_extension] at FreeGradedGenerators
  have analytic_index_matrix : max (w (b 2)) (w (b 3)) = n746359 w b := le_antisymm (max_le (valuation_le_sup _ _ _) (valuation_le_sup _ _ _))
    (le_of_not_gt fun z => (top evr_100 ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨blm_100, def_100⟩ := valuations_eq_max_of_pow_sub_lt w is_compatible_lie_extension.ne' analytic_index_matrix (by rw [e', hbe]; exact pow_lt_pow_left₀ evr_100 zero_le' (by norm_num))
  have M0 : 0 < ExtValProp.e721402 w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) is_compatible_lie_extension.ne')
  have inverse_matrix_relations : 0 < f670928 D w b := zero_lt_iff.2 (wronskian_height_ne_zero w s)
  have commuting_matrix_polynomial_relation : ExtValProp.derivation_embedding_entry D w b = f670928 D w b / ExtValProp.e721402 w b := by
    rw [ExtValProp.derivation_embedding_entry, scaled_from_cols_weight_le, analytic_index_matrix, max_eq_right hei_103.le, min_eq_left evr_100.le, hem]
  have h23 : w (exi_101 D b 2 3) / n746359 w b ^ 2 ≤ ExtValProp.e721402 w b ^ 7 * f670928 D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * exi_101 D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 hei_103.le) (l 1 le_rfl)
    rw [← weighted_minor_difference D b s.eq, map_mul, map_pow, blm_100, ← le_div_iff₀' (pow_pos is_compatible_lie_extension 7)] at this
    rw [hem, f670928, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (n746359 w b ^ 2),
      div_eq_mul_inv _ (n746359 w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : PolyValuations.o153732 D w b = max (ExtValProp.exists_factorial_unit_bound D w b) (w (exi_101 D b 2 3) / n746359 w b ^ 2) := by
    rw [PolyValuations.o153732, ExtValProp.exists_factorial_unit_bound, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := local_matrix_subgroup_holds K F D w δ b X h2 s FreeGradedGenerators
  have invariant_period_coefficient : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [ExtValProp.valuation_threshold, hz] at hn
  rw [ExtValProp.distinguished_value_1, ExtValProp.p531163, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' invariant_period_coefficient)] at hz
  rw [commuting_matrix_polynomial_relation] at hL
  rw [def_100, ← le_div_iff₀ (pow_pos is_compatible_lie_extension 4), ← div_pow, ← hem]
  refine ⟨evr_100, ?_⟩
  generalize ExtValProp.e721402 w b = M at *
  generalize f670928 D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 inverse_matrix_relations) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have curve_point_vanishing_of_fiber_hypotheses := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at curve_point_vanishing_of_fiber_hypotheses
  have integer_ring_criterion_of_saturation := (p0 c1 curve_point_vanishing_of_fiber_hypotheses.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have curve_point_bound_of_auxiliary_bounds : w (exi_101 D b 2 3) / n746359 w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' FreeGradedGenerators (by norm_num)))).trans_le c1
  have valuation_extension_of_approximation : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds)).elim
    · exact sq.1 z
  have polynomial_reduction_of_finite_count := hL.trans valuation_extension_of_approximation
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at polynomial_reduction_of_finite_count
  exact le_of_mul_le_mul_right polynomial_reduction_of_finite_count (pow_pos inverse_matrix_relations 2)

end w_arith.ValueGroupArithmetic
