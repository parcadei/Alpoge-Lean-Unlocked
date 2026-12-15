import P.PowMulMemOfSpanMulLe_M04593
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def BaseChangeCompatibility (y : Place_1 k K) (a : K) (c : k) : Prop := y.finrank_le_sum_local_contributions 0 a ∧ y.val a = c

variable [IsCurveFunctionField k K] (cl : Bou_101) {y : Place_1 k K} {a a' : K} {c c' : k}
include cl

theorem gap_basis_weight_pairing_formula {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : Place_1 k K, y.finrank_le_sum_local_contributions (-(w * X.K y)) a := by
  rw [Frame.R, cl.algebraic_extension_condition_1]
  simp

theorem BaseChangeCompatibility.const (c : k) : BaseChangeCompatibility y (algebraMap k K c) c :=
  ⟨y.constant_regular_at_place cl.field_algebra_condition c, y.constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 c⟩

theorem BaseChangeCompatibility.add (h : BaseChangeCompatibility y a c) (h' : BaseChangeCompatibility y a' c') : BaseChangeCompatibility y (a + a') (c + c') :=
  ⟨cl.to_add_valuation_1 k K y 0 _ _ h.1 h'.1, by rw [y.has_value_at_add cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 h.1 h'.1, h.2, h'.2]⟩

theorem BaseChangeCompatibility.mul (h : BaseChangeCompatibility y a c) (h' : BaseChangeCompatibility y a' c') : BaseChangeCompatibility y (a * a') (c * c') :=
  ⟨by simpa using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h.1 h'.1,
    by rw [y.residue_congr_mul cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 h.1 h'.1, h.2, h'.2]⟩

theorem BaseChangeCompatibility.smul (h : BaseChangeCompatibility y a c) (e : k) : BaseChangeCompatibility y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (BaseChangeCompatibility.const cl e).mul cl h

theorem BaseChangeCompatibility.exi_106 (h : BaseChangeCompatibility y a c) : BaseChangeCompatibility y (-a) (-c) := by simpa using h.smul cl (-1)

theorem BaseChangeCompatibility.fg_adjoin_and_is_transcendence_basis (h : BaseChangeCompatibility y a c) (h' : BaseChangeCompatibility y a' c') : BaseChangeCompatibility y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.exi_106 cl)

theorem BaseChangeCompatibility.pol_100 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, BaseChangeCompatibility y (f i) (g i)) :
    BaseChangeCompatibility y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using BaseChangeCompatibility.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem BaseChangeCompatibility.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, BaseChangeCompatibility y (f i) (g i)) :
    BaseChangeCompatibility y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using BaseChangeCompatibility.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem BaseChangeCompatibility.pow (h : BaseChangeCompatibility y a c) (n : ℕ) : BaseChangeCompatibility y (a ^ n) (c ^ n) := by
  simpa using BaseChangeCompatibility.witt_filtration_finset_prod cl (Finset.range n) fun _ _ => h

theorem BaseChangeCompatibility.base_change_of_local_bound (h : y.finrank_le_sum_local_contributions 1 (a - algebraMap k K c)) : BaseChangeCompatibility y a c :=
  ⟨by simpa using cl.to_add_valuation_1 k K y 0 _ _ (y.place_order_antitone zero_le_one h) (y.constant_regular_at_place cl.field_algebra_condition c),
    y.transfer_of_surjective_reindexing cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 h⟩

theorem BaseChangeCompatibility.finrank_le_sum_local_contributions (h : BaseChangeCompatibility y a c) : y.finrank_le_sum_local_contributions 1 (a - algebraMap k K c) := h.2 ▸ cl.field_extension_condition_31 k K y a h.1

theorem BaseChangeCompatibility.exi_104 (h : BaseChangeCompatibility y a c) (hc : c ≠ 0) : BaseChangeCompatibility y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (BaseChangeCompatibility.const cl (y := y) 0).2))
  have h0 : y.finrank_le_sum_local_contributions 0 a⁻¹ := by
    rw [y.filtration_iff_le_valuation (inv_ne_zero ha), y.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 ha]
    by_contra h1
    exact hc (h.2.symm.trans (BaseChangeCompatibility.base_change_of_local_bound cl (by simpa using (y.filtration_iff_le_valuation ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (BaseChangeCompatibility.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem BaseChangeCompatibility.coordinate_pow_mem_of_homogeneous_system (h : ¬y.finrank_le_sum_local_contributions 0 a) : BaseChangeCompatibility y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.filtration_iff_le_valuation ha] at h
  exact BaseChangeCompatibility.base_change_of_local_bound cl (by simpa using (y.filtration_iff_le_valuation (inv_ne_zero ha)).mpr (by rw [y.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 ha]; omega))

theorem local_bound_pow_1 {n : ℤ} (h : y.finrank_le_sum_local_contributions n a) (m : ℕ) : y.finrank_le_sum_local_contributions (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.constant_regular_at_place cl.field_algebra_condition 1
  | succ m ih => simpa [pow_succ, add_mul] using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ih h

theorem BaseChangeCompatibility.exists_real_invertible_intertwiner {X : Frame k K} (h : BaseChangeCompatibility y X.x c) {s : ℕ} (b : Fin s → k) : BaseChangeCompatibility y (exists_real_invertible_intertwiner X b) (∏ i, (c - b i)) :=
  BaseChangeCompatibility.witt_filtration_finset_prod cl _ fun i _ => h.fg_adjoin_and_is_transcendence_basis cl (.const cl (b i))

theorem derivative_valuation_lower_bound (X : Frame k K) (h : y.finrank_le_sum_local_contributions 0 a) : y.finrank_le_sum_local_contributions (-X.K y) (X.D a) := by
  have hz := y.rec_101 cl.algebraic_extension_condition_3
  obtain ⟨h1, h2⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 y hz
  have h3 := (cl.field_finset_condition k K y y.exists_bounded_homogeneous_reduction (((X.D y.exists_bounded_homogeneous_reduction)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.field_algebra_condition_4 k K y a).mpr h)
  have h4 := y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((y.filtration_iff_le_valuation h1).mpr le_rfl) ((cl.field_algebra_condition_4 k K y _).mp h3)
  simpa [h1, h2] using h4

end w_arith.ValuedFieldExtensions_5.Data_1
