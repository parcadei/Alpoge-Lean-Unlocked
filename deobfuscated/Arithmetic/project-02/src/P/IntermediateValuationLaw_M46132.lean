import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem intermediate_valuation_law : valued_extension_assertion := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' def_101 s2 ist_100 s1 r hr
  have k := hK L Ω F b S V hb hV
  have bounded_relation_complexity_of_section_coordinate : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, Place_1.valuation_eq_exp_neg_order] at def_101; exact zero_ne_one def_101
  have ra' : V.red (S.adj_100 β).1 a' ≠ 0 := fun h0 => by rw [h0, Place_1.valuation_eq_exp_neg_order] at ist_100; exact zero_ne_one ist_100
  have hu : a + a' ∈ V.Loc β C := (integral_places_subring V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.residue_reduction_add _ _ _ ha.2.1 ha'.2.1, (hV.ad_mul_vec_eq_zero_map _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.adj_100 β).1 (a + a') = V.red (S.adj_100 β).1 a' := by
    rw [hV.residue_reduction_add _ _ _ ha.2.2 ha'.2.2, (hV.ad_mul_vec_eq_zero_map _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.valuation_eq_one_iff_red_ne_zero hu.2.1).2 (e1 ▸ bounded_relation_complexity_of_section_coordinate)
  have mem_subfield_of_algebraic_sequence := (hV.valuation_eq_one_iff_red_ne_zero hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.eq_dehomogenization_of_homogeneous_iff β _ 1 (by simpa using u1), k.eq_dehomogenization_of_homogeneous_iff (S.adj_100 β) _ 1 (by simpa using mem_subfield_of_algebraic_sequence), one_smul, e1, e2, def_101,
    ist_100] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (integral_places_subring V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have exists_alg_equiv_of_fixed_values : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ exists_alg_equiv_of_fixed_values).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self exists_alg_equiv_of_fixed_values.ne']⟩
  have hc' : ∀ x, C x → x.finrank_le_sum_local_contributions 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => bounded_constant_belongs_to_localization V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := integral_places_subring V hC β C
  have h_loc_4948 : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact h_loc_4948.2.1, by rw [map_div₀, mem_subfield_of_algebraic_sequence, div_one]; exact h_loc_4948.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have cont_diff_at_smul_fderiv_apply : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := cont_diff_at_smul_fderiv_apply β.1 _ r (by rwa [hV.ext]) hr.2.1
    have exists_square_decomposition_of_quartic := cont_diff_at_smul_fderiv_apply (S.adj_100 β).1 _ r (by rwa [hV.ext]) hr.2.2
    have power_growth_estimate_of_le_pow := cont_diff_at_smul_fderiv_apply _ _ _ s2 (cm 2).2.2
    have infinite_place_nat_cast_5 := padic_condition_mul hC hV (β := S.adj_100 β) ⟨hu.2.2, Or.inr (e2 ▸ ist_100.ge)⟩ hr'.2.2 (g'.value q (by rwa [localization_adjoint_eq])).1
    have m : b (d 1) < 1 := (padic_condition_iff_valuation_lt_one (β := S.adj_100 β) hC hb hV).1 (by
      convert padic_polynomial_condition_sub hC hV (padic_polynomial_condition_sub hC hV infinite_place_nat_cast_5 (padic_polynomial_condition_of_small hV exists_square_decomposition_of_quartic)) (padic_polynomial_condition_of_small hV power_growth_estimate_of_le_pow) using 1
      rw [hq, hN]; ring)
    have definable_formula_exists_arrays : V.v (S.adj_100 β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ exists_square_decomposition_of_quartic ((hV.ext _ _).trans_lt m)) power_growth_estimate_of_le_pow
      rwa [mul_comm a, ← hN, ← hq, map_mul, mem_subfield_of_algebraic_sequence, one_mul] at this
    have exists_homogeneous_polynomial_over_algebra : V.padic_matrix_polynomial_condition β q := (pullback_place_iff hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [evaluation_eq_adjoint_of_local hb g g' hr']; exact ((pullback_place_iff hC).1 (padic_polynomial_condition_of_small hV definable_formula_exists_arrays)).2.2⟩
    have bracket_quadratic_form_le : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (cont_diff_at_smul_fderiv_apply _ _ _ s1 (cm 2).2.1)
      have spe_100 : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [spe_100, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (padic_condition_iff_valuation_lt_one (β := β) hC hb hV).1 (by simpa using padic_polynomial_condition_sub hC hV exists_homogeneous_polynomial_over_algebra (padic_polynomial_condition_of_small hV bracket_quadratic_form_le))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := bounded_constant_belongs_to_localization V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
