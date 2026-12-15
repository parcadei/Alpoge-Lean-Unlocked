module
public import P.FiniteSetLogBound_M32997
public import P.AbsCoeffProdLinearLe_M96140
public import P.NumberFieldRootConditionHolds_M28352
public import P.SumPlacesEqSumEmbeddings_M78099
public import P.NumberFieldAbsoluteValueConditionHolds_M72112
public import P.LogHeightEqSumOfUnitsOutside_M44756
public import P.LogHeightAlgebraMapEqFinrankMul_M91365

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 NumberField Height Polynomial Module

private theorem height_map_2 {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.number_field_polynomial_reduction_2.log_height_algebra_map_eq_finrank_mul_4
    (w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.dedekind_integrality_of_absolute_values w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.absolute_value_comparison_holds_1
      w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.number_field_absolute_value_condition_holds_6) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

private theorem height_invariant_under_conjugacy {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := height_map_2 φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := height_map_2 (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

theorem number_field_minpoly_criterion_1 : minpoly_coeff_height_bound_1 := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, is_unit_of_matrix_base_change⟩ :=
    w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.number_field_root_condition_holds ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have scaled_root_bound : ∀ j, ht (e j) = ht x := fun j => by
    refine height_invariant_under_conjugacy x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, is_unit_of_matrix_base_change, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← is_unit_of_matrix_base_change, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have exh_100 : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition.coeffHeight_1 L e k
  rw [← hcoeff, exh_100] at hbound
  simp only [exh_100, scaled_root_bound, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have h_loc_19600 : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← height_map_2 (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := h_loc_19600
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr

end w_arith.V.EffectiveHeightBounds.Moc_101
