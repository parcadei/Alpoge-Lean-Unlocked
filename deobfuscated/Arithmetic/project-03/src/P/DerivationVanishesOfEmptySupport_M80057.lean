module
public import P.NormPowEqNormCombine_M51217
public import P.FormalSeriesRelationLinearCombination_M15277

@[expose] public section
namespace w_arith.MonotoneChainCompleteness
open ProperIntegralVariety w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness.local_valuation_of_absolute_value_extension

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem is_unit_at_of_not_mem_support {D : V.CartierDivisor} {U : V.X.affineOpens} {f : V.K} (hf : D.regular_on_affine U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.log_has_finite_support_of_finite_ne_one) : is_unit_at x f := by
  have hD' : is_unit_at x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.cartier_eqn_ne_zero x)] at h

private theorem local_generators_associated {D : V.CartierDivisor} {y : V.X} {f g : V.K} (hf : is_unit_at y (f / D.eqn y))
    (hg : is_unit_at y (g / D.eqn y)) : is_unit_at y (f / g) := by
  have h := hf.mul hg.exi_104
  rwa [inv_div, div_mul_div_cancel₀ (D.cartier_eqn_ne_zero y)] at h

private theorem derivation_vanishes_of_empty_support {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F) {u v : V.K} (hu : is_unit_at P.pt u)
    (wed_100 : is_unit_at P.pt v) : P.value_1 (u / v) = P.value_1 u * (P.value_1 v)⁻¹ := by
  rw [div_eq_mul_inv, P.theta_eq_base_mul_eval hu.2.1 wed_100.2.2, P.value_inv_of_ne_zero wed_100]

private theorem log_norm_ratio_bound (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (wed_100 : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero wed_100))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero wed_100 (inv_ne_zero hu))) hC
  rw [hquot u v hu wed_100] at hB'
  rw [hquot v u wed_100 hu] at hC'
  have h_loc_6961 := Real.log_nonneg (hbound B)
  have h_loc_13934 := Real.log_nonneg (hbound C)
  have eva_108 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (eva_108 A) (eva_108 B)) (eva_108 C),
    Real.log_mul (eva_108 A) (eva_108 B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem valuation_extension_condition_holds_5 : local_valuation_of_absolute_value_extension := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases eva_108 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ eva_108⟩
  choose matrix_transform_condition fx variable_degree_and_coeff_le exists_nonarchimedean_product_approximation hxU hfx htx h_le_3333 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, ten_101⟩ := hC k V U (fun x => (matrix_transform_condition x).1) eva_108 hxU
  obtain ⟨M, hM⟩ := formal_series_relation_linear_combination hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have h_loc_13370 : ∀ x (j : Fin (variable_degree_and_coeff_le x)), ∀ y ∈ (matrix_transform_condition x).1, formal_series_relation y (exists_nonarchimedean_product_approximation x j) := fun x j =>
    (htx x (exists_nonarchimedean_product_approximation x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (matrix_transform_condition x).1 → is_unit_at y (f / fx x) := fun x y hy hyx =>
    local_generators_associated (hf y hy) (hfx x y hyx)
  have h_mem_105 : ∀ x, ∀ y ∈ U.1, y ∈ (matrix_transform_condition x).1 → is_unit_at y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).exi_104
  have local_sq_error_cutoff_estimate : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (matrix_transform_condition (xa a)).1 → formal_series_relation y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 →
        formal_series_relation P.pt h → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value_1 (g a)) →
          w.norm (P.value_1 h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := ten_101 a h hh
    exact formal_relation_at_vanishing_point hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT h_loc_17465 using fun a (j : Fin (variable_degree_and_coeff_le (xa a))) => local_sq_error_cutoff_estimate a (exists_nonarchimedean_product_approximation (xa a) j) fun y _ hy => h_loc_13370 _ j y hy
  choose global_valuation_condition_19 h_loc_1709 using fun a => local_sq_error_cutoff_estimate a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose analytic_function_subring h_loc_19003 using fun a => local_sq_error_cutoff_estimate a (fx (xa a) / f) fun y hy hyx => (h_mem_105 _ y hy hyx).2.1
  choose compatible_submonoid h_loc_12515 using fun a => h_le_3333 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, compatible_submonoid a * global_valuation_condition_19 a * analytic_function_subring a, fun F _ _ _ P w h_loc_16544 h_loc_22298 h_loc_11712 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w h_loc_16544 h_loc_11712
  have hga : is_unit_at P.pt (g a) := by
    refine P.value_ne_zero_iff_is_unit_at_1.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (matrix_transform_condition (xa a)).1 := (hreg a P.pt h_loc_16544).2.2 hga
  have hfP : is_unit_at P.pt f := is_unit_at_of_not_mem_support hf h_loc_16544 h_loc_22298
  have h_loc_16570 : is_unit_at P.pt (fx (xa a)) := is_unit_at_of_not_mem_support (hfx _) hPx h_loc_22298
  have h_analytic_53 := h_loc_12515 a F P w hPx h_loc_22298 fun j =>
    (h_loc_17465 a j F P w h_loc_16544 (h_loc_13370 _ j _ hPx) h_loc_11712 ha).trans (bound_le_bound_prod hL w (NT a) j)
  have hQa := h_loc_1709 a F P w h_loc_16544 (hquot _ _ h_loc_16544 hPx).2.1 h_loc_11712 ha
  have h_loc_13567 := h_loc_19003 a F P w h_loc_16544 (h_mem_105 _ _ h_loc_16544 hPx).2.1 h_loc_11712 ha
  rw [derivation_vanishes_of_empty_support P hfP h_loc_16570] at hQa
  rw [derivation_vanishes_of_empty_support P h_loc_16570 hfP] at h_loc_13567
  have bounded_field_representation_one : 1 ≤ w.bound (compatible_submonoid a * global_valuation_condition_19 a * analytic_function_subring a) := ((hL F).2.1 w _ 1).1
  exact (log_norm_ratio_bound hL w (P.value_ne_zero_iff_is_unit_at_1.2 hfP) (P.value_ne_zero_iff_is_unit_at_1.2 h_loc_16570) h_analytic_53 hQa h_loc_13567).trans
    (Real.log_le_log (one_pos.trans_le bounded_field_representation_one) (bound_le_bound_prod hL w (fun a => compatible_submonoid a * global_valuation_condition_19 a * analytic_function_subring a) a))

end w_arith.MonotoneChainCompleteness
