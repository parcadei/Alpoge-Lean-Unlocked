import P.TypeARootRelations_M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem integral_polynomial_hypothesis_of_aux_conditions : absolute_value_bound_condition → binary_polynomial_fiber_criterion → integral_polynomial_hypothesis := by
  intro field_condition_7 field_condition_imp L _ m O₁ O₂ SubspaceDivisorData c₁ c₂ exists_weighted_homogeneous_monic_relation h
  have ope_100 := fun G : L[X][X] => field_condition_7 L m m 0 0 G 0
  have c₁' := (ope_100 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], IsCurveFunctionField m O → ∀ x y, x ∈ homogeneous_system_of_integral_extension (swap O) y ↔ y ∈ homogeneous_system_of_integral_extension O x := fun O c x y => by
    rw [(field_condition_imp L m _ y ((ope_100 O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (field_condition_imp L m _ x c).2.2, ← (ope_100 O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := bivariate_degree_1 O₁ * degree_of_var_sub_const_le_one O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ SubspaceDivisorData, ∑ y ∈ homogeneous_system_of_integral_extension O₁ v, if x' ∈ homogeneous_system_of_integral_extension (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ SubspaceDivisorData, ∀ y ∈ homogeneous_system_of_integral_extension O₁ v, (SubspaceDivisorData.filter fun x' => x' ∈ homogeneous_system_of_integral_extension (swap O₂) y) = homogeneous_system_of_integral_extension (swap O₂) y := by
    intro v wed_100 y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v wed_100).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ SubspaceDivisorData, c x' = ∑ h_arg_14555 ∈ SubspaceDivisorData, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v wed_100 => ?_
    rw [sum_comm, hn, ← (h v wed_100).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v wed_100 y hy, (h v wed_100).1.2 y hy]
  have le : ∀ x' ∈ SubspaceDivisorData, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ SubspaceDivisorData, ∑ y ∈ homogeneous_system_of_integral_extension O₂ x', if v ∈ homogeneous_system_of_integral_extension (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ homogeneous_system_of_integral_extension O₂ x', degree_of_var_sub_const_le_one O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (ope_100 O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v wed_100 => (mem_filter.1 wed_100).2).trans (field_condition_imp L m _ y c₁').2.1
      _ ≤ degree_of_var_sub_const_le_one O₁ * bivariate_degree_1 O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (field_condition_imp L m _ x' c₂).2.1
      _ ≤ n := exists_weighted_homogeneous_monic_relation
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold normalized_coordinate_ratio
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ SubspaceDivisorData, (n : L) * v = ∑ x' ∈ SubspaceDivisorData, ∑ v ∈ SubspaceDivisorData, ∑ y ∈ homogeneous_system_of_integral_extension O₁ v, if x' ∈ homogeneous_system_of_integral_extension (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v wed_100 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v wed_100 y hy]

theorem eval_zero_combination_eq_sq : number_field_polynomial_bound := by
  intro L _ _ O₁ O₂ SubspaceDivisorData eva_108 h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, wed_100, hmax⟩ := exists_max_image SubspaceDivisorData (fun v => Complex.normSq (φ v)) eva_108
  refine ⟨v, wed_100, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v wed_100
  have e : ∑ y ∈ homogeneous_system_of_integral_extension O₁ v, ∑ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ homogeneous_system_of_integral_extension O₁ v, ∑ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, (v - x') = (degree_of_var_sub_const_le_one O₂ : L) * v - ∑ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, normalized_coordinate_ratio, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ SubspaceDivisorData, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ homogeneous_system_of_integral_extension O₁ v, ∀ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end NumberFieldPolynomials_1.RationalBoxApproximation
