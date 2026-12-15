import P.LocalFactorCongruence_M01563

noncomputable section

namespace w_arith.ValuativeSubspaces.dyadic_derivation_condition

open IntermediateFieldIndependence_2 uniform_ideal_estimate Height indexed_field_extension_principle IntermediateField Module
open scoped Classical NNReal

namespace FieldGeneratorHeight

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_sup_eq_max {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem log_sup_one_eq_max (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-eta_100 x) := by
  rw [eta_100, neg_neg]
  rcases le_total 1 x with e | e
  · rw [log_sup_eq_max le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem size_singleton (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem log_sup_coordinate_system (hM : ValuationActionHypotheses L t) (a : Ω) : Isn_100 fun b : AbsoluteValueExtensionPoint L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [log_sup_one_eq_max]
  by_cases h : a = 0
  · simpa [h, ratio_multiplier_zero, Pi.zero_def] using nonsingular_zero_1 (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem exists_integral_polynomial_simple_root (hM : ValuationActionHypotheses L t) (i : K → Ω) (A : Finset K) :
    (Isn_100 fun b : AbsoluteValueExtensionPoint L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : AbsoluteValueExtensionPoint L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using nonsingular_zero_1 (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : AbsoluteValueExtensionPoint L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← log_sup_eq_max le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (log_sup_coordinate_system hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => log_sup_one_eq_max x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end FieldGeneratorHeight

open FieldGeneratorHeight in
theorem intermediate_field_independence_7 : intermediate_field_independence_condition := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.valuation_group_data.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.valuation_extension_condition_77.pol_100 hM.both A _ fun a _ => log_sup_coordinate_system hM (i a)
  simp only [ValuativeSubspaces.ht, size_singleton, id]
  rw [← h2]
  exact hM.valuation_extension_condition_77.mono hM.both (exists_integral_polynomial_simple_root hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (exists_integral_polynomial_simple_root hM i A).2 b

end w_arith.ValuativeSubspaces.dyadic_derivation_condition
