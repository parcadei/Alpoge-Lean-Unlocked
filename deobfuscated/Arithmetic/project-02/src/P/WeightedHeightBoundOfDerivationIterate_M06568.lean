import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem weighted_height_bound_of_derivation_iterates : valuation_base_change_criterion := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.has_100
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, lie_bracket_matrix_intertwine, -, bracket_map_of_fixed_vector⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • exists_linear_derivation_matrix Ω s - ∑ y ∈ Y, Finsupp.single y 1 : CartierDivisor Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s - ∑ y ∈ Y, Finsupp.single y 1 : CartierDivisor Ω F) ≤ galois_double_theta_translate Ω (n • exists_linear_derivation_matrix Ω s) :=
    theta_translate_mono hC.algebraic_extension_condition_1 (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • exists_linear_derivation_matrix Ω s - ∑ y ∈ Y, Finsupp.single y 1 : CartierDivisor Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3)
  have ho : ∀ j φ, y.finrank_le_sum_local_contributions j (φ / y.exists_bounded_homogeneous_reduction ^ (n * low s y)) ↔ y.finrank_le_sum_local_contributions (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [Place_1.finrank_le_sum_local_contributions]
    rw [y.filtration_iff_le_valuation h, y.filtration_iff_le_valuation (div_ne_zero h hp), y.ord_div hC.intermediate_field_polynomial_condition_holds_6 h hp,
      y.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 (y.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3), y.rec_101 hC.algebraic_extension_condition_3, hE]
    omega
  have hr : ∀ φ ∈ galois_double_theta_translate Ω E, y.finrank_le_sum_local_contributions 0 (φ / y.exists_bounded_homogeneous_reduction ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.algebraic_extension_condition_1 Ω F _ _).1 h y)
  let μ₀ : galois_double_theta_translate Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.exists_bounded_homogeneous_reduction ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.exists_integral_fraction_of_valuation_le_one hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ galois_double_theta_translate Ω E, μ φ = y.val (φ / y.exists_bounded_homogeneous_reduction ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : galois_double_theta_translate Ω E ⊓ LinearMap.ker μ = galois_double_theta_translate Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.place_val_eq_zero_iff hC (hr φ h1), ho] at h2
      refine (hC.algebraic_extension_condition_1 Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.algebraic_extension_condition_1 Ω F _ _).1 h1 x
    · intro h
      have h1 := theta_translate_mono hC.algebraic_extension_condition_1 (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.place_val_eq_zero_iff hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.algebraic_extension_condition_1 Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ galois_double_theta_translate Ω E, μ v ≠ 0
  · have hm := (affine_height_estimate hF ht hs0 y).expansion_const_mul (k.valuation_matrix_of_block_normal_form ht) (-n)
    have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s y b.1 ^ n)⁻¹) = fun b => -n * eta_100 (exists_column_choice_for_det_product s y b.1) :=
      funext fun b => by rw [val_102, matrix_bounds_of_pow, neg_mul]
    have := ((k.meromorphic_height_condition L Ω t ht F _ _ μ (fun b => (exists_column_choice_for_det_product s y b.1 ^ n)⁻¹)
      ((k.valuation_group_data.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (lie_bracket_matrix_intertwine b))).2 (e ▸ hm.1)).1 fun b v wed_100 => by
        rw [hμ' v wed_100, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (lie_bracket_matrix_intertwine b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle wed_100)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v wed_100 => by_contra fun h' => h ⟨v, wed_100, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) bracket_map_of_fixed_vector
    linarith

end w_arith.ValuedFieldExtensions_5.Inter
