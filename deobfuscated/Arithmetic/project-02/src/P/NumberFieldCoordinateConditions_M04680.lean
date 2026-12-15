import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

namespace IntegralIntermediateField

open IntermediateFieldIndependence_2 Filter Polynomial

section Num_100

variable {I : Type} (L : Filter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (Φ : ∀ i, F₀ → F i) (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i))

def Num_100 (f : F₀) : Prop := ∀ᶠ i in L, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

variable {L Φ} (hΦ : EventuallyFieldHom L Φ)
include hΦ

theorem lie_word_bound_add {a b : F₀} (ha : Num_100 L Φ X₀ D a) (hb : Num_100 L Φ X₀ D b) : Num_100 L Φ X₀ D (a + b) := by
  filter_upwards [ha, hb, hΦ.add a b, hΦ.add (X₀.D a) (X₀.D b)] with i h1 h2 h3 h4
  rw [h3, map_add, h1, h2, map_add X₀.D, h4]
  ring

theorem prime_power_window_mul {a b : F₀} (ha : Num_100 L Φ X₀ D a) (hb : Num_100 L Φ X₀ D b) : Num_100 L Φ X₀ D (a * b) := by
  filter_upwards [ha, hb, hΦ.mul a b, hΦ.add (a * X₀.D b) (b * X₀.D a), hΦ.mul a (X₀.D b),
    hΦ.mul b (X₀.D a)] with i h1 h2 h3 h4 h5 abv_100
  rw [h3, Derivation.leibniz, Derivation.leibniz X₀.D, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h4, h5, abv_100, h1, h2]
  ring

theorem prime_power_window_algebra_map {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (c : k₀) :
    Num_100 L Φ X₀ D (algebraMap k₀ F₀ c) := by
  filter_upwards [hc c, hΦ.exists_bounded_local_ideal_expansion] with i h1 h2
  rw [h1, Derivation.map_algebraMap, Derivation.map_algebraMap, h2, zero_mul]

theorem prime_power_window_of_integral_extension : Num_100 L Φ X₀ D X₀.x := by
  filter_upwards [hΦ.one] with i h1
  rw [X₀.hD, h1, one_mul]

theorem eventually_map_sum_mul_pow (s : Finset ℕ) (g : ℕ → F₀) (f : F₀) :
    ∀ᶠ i in L, Φ i (∑ j ∈ s, g j * f ^ j) = ∑ j ∈ s, Φ i (g j) * Φ i f ^ j := by
  filter_upwards [hΦ.weighted_laurent_linear_combination s g fun j => f ^ j, (eventually_all_finset s).mpr fun j _ => hΦ.pow f j]
    with i h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]

theorem prime_power_window_of_simple_root (s : Finset ℕ) (c : ℕ → F₀) (f : F₀) (hc : ∀ j ∈ s, Num_100 L Φ X₀ D (c j))
    (h0 : ∑ j ∈ s, c j * f ^ j = 0) (h1 : ∑ j ∈ s, c j * j * f ^ (j - 1) ≠ 0) : Num_100 L Φ X₀ D f := by
  set A := ∑ j ∈ s, c j * j * f ^ (j - 1) with hA
  set B := ∑ j ∈ s, X₀.D (c j) * f ^ j with hB
  have hD : B + A * X₀.D f = 0 := by
    calc B + A * X₀.D f = ∑ j ∈ s, (X₀.D (c j) * f ^ j + c j * j * f ^ (j - 1) * X₀.D f) := by
          rw [hA, hB, Finset.sum_mul, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ s, X₀.D (c j * f ^ j) := Finset.sum_congr rfl fun j _ => by
          rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          ring
      _ = 0 := by rw [← map_sum, h0, map_zero]
  filter_upwards [hΦ.local_factor_congruence h1, (eventually_all_finset s).mpr hc, eventually_map_sum_mul_pow hΦ s c f, hΦ.exists_bounded_local_ideal_expansion,
    eventually_map_sum_mul_pow hΦ s (fun j => X₀.D (c j)) f, hΦ.add B (A * X₀.D f), hΦ.mul A (X₀.D f),
    hΦ.weighted_laurent_linear_combination s (fun j => c j * j) fun j => f ^ (j - 1),
    (eventually_all_finset s).mpr fun j _ => hΦ.mul (c j) (j : F₀),
    (eventually_all_finset s).mpr fun j _ => hΦ.natCast j,
    (eventually_all_finset s).mpr fun j _ => hΦ.pow f (j - 1)] with i e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 differential_control_of_integrality field_condition_of_matrix_valuation frame_sub_ne_zero h_loc_8636
  have tendsto_inv_pow_at_top_zero : ∑ j ∈ s, Φ i (c j) * Φ i f ^ j = 0 := by rw [← spe_100, h0, finite_prime_condition_of_max_valuation_diff]
  have r1 := congrArg (D i) tendsto_inv_pow_at_top_zero
  rw [map_sum, map_zero] at r1
  have r2 : ∑ j ∈ s, D i (Φ i (c j) * Φ i f ^ j) =
      Φ i B * D i (Φ i X₀.x) + Φ i A * D i (Φ i f) := by
    rw [integral_polynomial_hypothesis_of_aux_conditions, hA, differential_control_of_integrality, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      e2 j hj, field_condition_of_matrix_valuation j hj, frame_sub_ne_zero j hj, h_loc_8636 j hj]
    ring
  have add_le_mul_add_div : Φ i B + Φ i A * Φ i (X₀.D f) = 0 := by rw [← h_loc_14860, ← eval_zero_combination_eq_sq, hD, finite_prime_condition_of_max_valuation_diff]
  rw [r2] at r1
  apply mul_left_cancel₀ e1
  have : Φ i B = -(Φ i A * Φ i (X₀.D f)) := eq_neg_of_add_eq_zero_left add_le_mul_add_div
  rw [this] at r1
  linear_combination r1

theorem prime_power_window_inv {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) {a : F₀}
    (ha : Num_100 L Φ X₀ D a) : Num_100 L Φ X₀ D a⁻¹ := by
  by_cases h : a = 0
  · simpa [h] using prime_power_window_algebra_map X₀ D hΦ hc 0
  · refine prime_power_window_of_simple_root X₀ D hΦ (Finset.range 2) (fun j => if j = 0 then -1 else a) a⁻¹ (fun j _ => ?_) ?_ ?_
    · split_ifs
      · simpa using prime_power_window_algebra_map X₀ D hΦ hc (-1)
      · exact ha
    · simp [Finset.sum_range_succ, mul_inv_cancel₀ h]
    · simpa [Finset.sum_range_succ] using h

def eventual_constants_field {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) :
    IntermediateField k₀ F₀ where
  carrier := {f | Num_100 L Φ X₀ D f}
  mul_mem' := prime_power_window_mul X₀ D hΦ
  one_mem' := by simpa using prime_power_window_algebra_map X₀ D hΦ hc 1
  add_mem' := lie_word_bound_add X₀ D hΦ
  zero_mem' := by simpa using prime_power_window_algebra_map X₀ D hΦ hc 0
  algebraMap_mem' := prime_power_window_algebra_map X₀ D hΦ hc
  inv_mem' _ ha := prime_power_window_inv X₀ D hΦ hc ha

theorem curve_function_field_subspace_bound [IsCurveFunctionField k₀ F₀] (hP : intermediate_field_polynomial_condition_13) {φ : I → k₀ → k}
    (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (f : F₀) :
    Num_100 L Φ X₀ D f := by
  have hx : ∀ c : k₀, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
    have h1 := X₀.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have := (hP k₀ F₀ X₀.x hx).1
  have hK : IntermediateField.adjoin k₀ {X₀.x} ≤ eventual_constants_field X₀ D hΦ hc :=
    IntermediateField.adjoin_simple_le_iff.mpr (prime_power_window_of_integral_extension X₀ D hΦ)
  have hint : IsIntegral (IntermediateField.adjoin k₀ {X₀.x}) f := IsIntegral.of_finite _ f
  have : CharZero k₀ := IsCurveFunctionField.field_identity_eq (F := F₀)
  have : CharZero F₀ := (RingHom.charZero_iff (algebraMap k₀ F₀).injective).mp inferInstance
  have : CharZero (IntermediateField.adjoin k₀ {X₀.x}) :=
    (RingHom.charZero_iff (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀).injective).mpr inferInstance
  have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  set q := (minpoly (IntermediateField.adjoin k₀ {X₀.x}) f).map
    (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀) with hq
  refine prime_power_window_of_simple_root X₀ D hΦ q.support q.coeff f (fun j _ => ?_) ?_ ?_
  · rw [hq, Polynomial.coeff_map]
    exact hK (Subtype.property _)
  · have h0 : q.eval f = 0 := by rw [hq, eval_map_algebraMap, minpoly.aeval]
    rwa [eval_eq_sum, Polynomial.sum_def] at h0
  · have h1 : q.derivative.eval f ≠ 0 := by
      rw [hq, derivative_map, eval_map_algebraMap]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ f)
    rwa [derivative_eval, Polynomial.sum_def] at h1

end Num_100

end IntegralIntermediateField

theorem intermediate_field_integrality_reduction : integral_extension_of_nonsingular_lift_data := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_loc_23776 X₀ D f
  exact IntegralIntermediateField.curve_function_field_subspace_bound X₀ D h_loc_23776.hom hL.divisor_degree_1 h_loc_23776.comm f

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
