import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace equivariant_radial_contraction_of_reduction

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem valuation_eq_complexity {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem mul_generator_pow {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_mul_div_two_le {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem exists_homogeneous_polynomial_over_algebra (hF : QuadraticValuationEstimates w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem delta_one_le_of_leibniz (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact valuation_eq_complexity w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem quadratic_residual_le_two (hF : QuadraticValuationEstimates w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem gram_form_product_difference (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticValuationEstimates w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) ≤ S := le_max_left _ _
  have det_eq_weight_two_minor : max (w (sec_103 D δ g' h)) (max (w (exists_integral_adjoint_separator D g')) (w (exists_integral_adjoint_separator D h))) ≤ S := le_max_right _ _
  have blo_104 : w (sec_103 D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (sec_103 D δ g' h) ≤ S := (le_max_left _ _).trans det_eq_weight_two_minor
  have ha : w (exists_integral_adjoint_separator D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (exists_integral_adjoint_separator D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans det_eq_weight_two_minor
  have hb : w (exists_integral_adjoint_separator D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h - gram_form_eq_quadratic_of_sum D δ q g' h =
      2 * (sec_103 D δ g h * sec_103 D δ g' h) + ε * ε / 2 * (exists_integral_adjoint_separator D h * exists_integral_adjoint_separator D h) +
      ε * ((sec_103 D δ g h + sec_103 D δ g' h) * exists_integral_adjoint_separator D h) + R * (exists_integral_adjoint_separator D h * exists_integral_adjoint_separator D h) +
      2 * (q h / h ^ 2 * (exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D g')) := by
    subst hε hR
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have congruent_one_pow : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact mul_generator_pow w le_rfl (mul_generator_pow w blo_104 hJ')
  · exact mul_generator_pow w (valuation_mul_div_two_le w h2 congruent_one_pow congruent_one_pow) (mul_generator_pow w hb hb)
  · exact mul_generator_pow w congruent_one_pow (mul_generator_pow w (w.map_add_le blo_104 hJ') hb)
  · exact mul_generator_pow w hR1 (mul_generator_pow w hb hb)
  · simpa only [one_mul] using mul_generator_pow w le_rfl (mul_generator_pow w (exists_homogeneous_polynomial_over_algebra w δ q hF hh) (mul_generator_pow w ha ha'))

theorem gram_form_diagonal_bound (h2 : (2 : F) ≠ 0)
    (log_height_add_le_of_finrank_le : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticValuationEstimates w δ q) {h : F} (hh : h ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q (-1) h - exists_integral_adjoint_separator D h ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 := by
  have has_matrix_derivative_at_ratio : δ 0 = 0 := by
    have := log_height_add_le_of_finrank_le 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have tan_101 : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have exists_normalized_moment_derivative := delta_one_le_of_leibniz w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 (-1)
    simp only [add_neg_cancel, has_matrix_derivative_at_ratio, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact valuation_eq_complexity w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) exists_normalized_moment_derivative)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, has_matrix_derivative_at_ratio, tan_101, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    valuation_eq_complexity w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (quadratic_residual_le_two w δ q hF))
        (valuation_mul_div_two_le w h2 exists_normalized_moment_derivative hdm))
  have key : gram_form_eq_quadratic_of_sum D δ q (-1) h - exists_integral_adjoint_separator D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * exists_integral_adjoint_separator D h ^ 2 := by
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem gram_diagonal_sub_log_deriv_sq_le (hF : QuadraticValuationEstimates w δ q) {h : F} (hh : h ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q h h - exists_integral_adjoint_separator D h ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 := by
  have key : gram_form_eq_quadratic_of_sum D δ q h h - exists_integral_adjoint_separator D h ^ 2 = 2 * (q h / h ^ 2) * exists_integral_adjoint_separator D h ^ 2 := by
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (exists_homogeneous_polynomial_over_algebra w δ q hF hh)) le_rfl

theorem gram_form_mixed_bound (h2 : (2 : F) ≠ 0)
    (log_height_add_le_of_finrank_le : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : QuadraticValuationEstimates w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (h_le_3732 : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h -
      h * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g)) ≤
      w 2 * max (w (sec_103 D δ g (1 + h))) (w (exists_integral_adjoint_separator D g)) * w (exists_integral_adjoint_separator D g) := by
  have h_ne_zero_173 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have exists_normalized_moment_derivative := delta_one_le_of_leibniz w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left h_le_3732
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, h_arg_13085⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, h_arg_13123⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, h_arg_8588⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * gram_form_eq_quadratic_of_sum D δ q g (1 + h) - h ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h -
      h * exists_integral_adjoint_separator D g * (exists_integral_adjoint_separator D h - exists_integral_adjoint_separator D g) =
      -((1 + h) * sec_103 D δ g (1 + h) * (δ 1 + e) * exists_integral_adjoint_separator D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * exists_integral_adjoint_separator D g ^ 2 := by
    subst h_arg_13085 h_arg_13123 h_arg_8588
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le exists_normalized_moment_derivative (h_arg_13085 ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' h_le_3732
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (h_arg_13123 ▸ hA) (h_arg_8588 ▸ quadratic_residual_le_two w δ q hF)) h2h)
      (valuation_mul_div_two_le w h2 exists_normalized_moment_derivative hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (sec_103 D δ g (1 + h))) (w (exists_integral_adjoint_separator D g)) * w 2 * w (exists_integral_adjoint_separator D g) :=
          mul_generator_pow w (mul_generator_pow w (mul_generator_pow w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (exists_integral_adjoint_separator D g) * w (exists_integral_adjoint_separator D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (sec_103 D δ g (1 + h))) (w (exists_integral_adjoint_separator D g)) * w (exists_integral_adjoint_separator D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end equivariant_radial_contraction_of_reduction

theorem equivariant_radial_contraction_of_reduction : EquivariantRadialContraction := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have h_loc_9568 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have log_height_add_le_of_finrank_le : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨equivariant_radial_contraction_of_reduction.gram_form_product_difference D w δ q h_loc_9568 hmul hF hg hh hg',
    equivariant_radial_contraction_of_reduction.gram_form_diagonal_bound D w δ q h_loc_9568 log_height_add_le_of_finrank_le hmul hF hh, equivariant_radial_contraction_of_reduction.gram_diagonal_sub_log_deriv_sq_le D w δ q hF hh,
    fun h_le_3732 hH => equivariant_radial_contraction_of_reduction.gram_form_mixed_bound D w δ q h_loc_9568 log_height_add_le_of_finrank_le hmul hF hg hh h_le_3732 hH⟩

end w_arith.LevelSeven_1
