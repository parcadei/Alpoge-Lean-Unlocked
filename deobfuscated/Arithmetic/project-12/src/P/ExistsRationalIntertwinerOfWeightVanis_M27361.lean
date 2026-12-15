import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_difference_bound_1

theorem multiplier_le_cubic {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [eta_100, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem le_of_multiplier_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : sum_109 a = 0) (hb' : sum_109 b = 0)
    (h : eta_100 a ≤ eta_100 b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [eta_100, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [sum_109, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [sum_109, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : DirectionalValuationData 2 K F D) (d : S.Dir)

theorem base_le_of_directional_le {x y : F} (h : S.w d x ≤ S.w d y) : S.wei_121 x ≤ S.wei_121 y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := multiplier_le_cubic ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact le_of_multiplier_le ((S.wei_121).ne_zero_iff.mpr hx) ((S.wei_121).ne_zero_iff.mpr hy) (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y) h1

theorem directional_power_bound {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.wei_121 x ≤ S.wei_121 c * max (S.wei_121 a) (S.wei_121 b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := base_le_of_directional_le S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := base_le_of_directional_le S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem quadratic_estimates_of_direction {δ q : F → F} (h : QuadraticValuationEstimates (S.w d) δ q) : QuadraticValuationEstimates S.wei_121 δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact base_le_of_directional_le S d h1
  add g g' := directional_power_bound S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := base_le_of_directional_le S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end valuation_difference_bound_1

namespace valuation_difference_bound_1

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 h_le_8259 q0 bracket_quadratic_form_le : F → F) (φ : F)

omit [CharZero F] in
theorem effective_bound_of_prime_power_window : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem value_two_pos : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (h_le_8259 g - δ0 g - φ * D g) / 2

def exists_rational_intertwiner_of_weight_vanishing (g : F) : F := bracket_quadratic_form_le g - q0 g - r D δ0 h_le_8259 φ g ^ 2

theorem derivation_correction_formula (g : F) : h_le_8259 g = δ0 g + φ * D g + 2 * r D δ0 h_le_8259 φ g := by
  unfold r; ring

variable {D v δ0 h_le_8259 q0 bracket_quadratic_form_le φ}
variable (hc : ∀ g, v (h_le_8259 g - δ0 g - φ * D g) ≤ v 2 * v g) (pair_eq_code_of_equality : QuadraticValuationEstimates v δ0 q0)
  (f1 : QuadraticValuationEstimates v h_le_8259 bracket_quadratic_form_le) (a0 : WeightedFiberEstimate 2 v δ0)
include hc

theorem compare_matrix_subspace_sequences (g : F) : v (r D δ0 h_le_8259 φ g) ≤ v g := by
  have e : h_le_8259 g - δ0 g - φ * D g = 2 * r D δ0 h_le_8259 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (value_two_pos v)).mp h

include pair_eq_code_of_equality f1

theorem automorphic_norm_le (x : F) : v (exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ x) ≤ v x ^ 2 := by
  unfold exists_rational_intertwiner_of_weight_vanishing
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (pair_eq_code_of_equality.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (compare_matrix_subspace_sequences hc x) 2

include a0

theorem quadratic_add_error_le (x y : F) :
    v (exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ (x + y) - exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ x - exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have h_ne_zero_861 := pair_eq_code_of_equality.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ (x + y) - exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ x - exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ y =
      (bracket_quadratic_form_le (x + y) - bracket_quadratic_form_le x - bracket_quadratic_form_le y - x * y - ((h_le_8259 (x + y) - h_le_8259 x - h_le_8259 y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) -
      2 * (r D δ0 h_le_8259 φ x * r D δ0 h_le_8259 φ y) -
      2 * ((r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) * r D δ0 h_le_8259 φ x) -
      2 * ((r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) * r D δ0 h_le_8259 φ y) := by
    rw [derivation_correction_formula D δ0 h_le_8259 φ (x + y), derivation_correction_formula D δ0 h_le_8259 φ x, derivation_correction_formula D δ0 h_le_8259 φ y, map_add D x y]
    unfold exists_rational_intertwiner_of_weight_vanishing; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have h_loc_15028 := (compare_matrix_subspace_sequences hc x).trans hx
  have h_le_1430 := (compare_matrix_subspace_sequences hc y).trans hy
  have hRs := (compare_matrix_subspace_sequences hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs h_loc_15028) h_le_1430
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 h_le_8259 φ x * r D δ0 h_le_8259 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' h_loc_15028 h_le_1430)
  have h5 : v (2 * ((r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) * r D δ0 h_le_8259 φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_loc_15028)
  have abv_100 : v (2 * ((r D δ0 h_le_8259 φ (x + y) - r D δ0 h_le_8259 φ x - r D δ0 h_le_8259 φ y) * r D δ0 h_le_8259 φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_le_1430)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_ne_zero_861) h3) h4) h5) abv_100

theorem quadratic_bracket_valuation_bound (x y : F) :
    v (exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ (x * y) - x ^ 2 * exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ y -
      y ^ 2 * exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have h_ne_zero_861 := pair_eq_code_of_equality.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ (x * y) - x ^ 2 * exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ y -
      y ^ 2 * exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ x =
      (bracket_quadratic_form_le (x * y) - x ^ 2 * bracket_quadratic_form_le y - y ^ 2 * bracket_quadratic_form_le x - ((h_le_8259 (x * y) - x * h_le_8259 y - y * h_le_8259 x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) -
      2 * ((x * y) * (r D δ0 h_le_8259 φ x * r D δ0 h_le_8259 φ y)) -
      2 * ((r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) *
        (x * r D δ0 h_le_8259 φ y)) -
      2 * ((r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) *
        (y * r D δ0 h_le_8259 φ x)) := by
    rw [derivation_correction_formula D δ0 h_le_8259 φ (x * y), derivation_correction_formula D δ0 h_le_8259 φ x, derivation_correction_formula D δ0 h_le_8259 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold exists_rational_intertwiner_of_weight_vanishing; ring
  rw [e]
  have h_loc_15028 := compare_matrix_subspace_sequences hc x
  have h_le_1430 := compare_matrix_subspace_sequences hc y
  have hxy : v (x * r D δ0 h_le_8259 φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl h_le_1430
  have hyx : v (y * r D δ0 h_le_8259 φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl h_loc_15028
  have hRs : v (r D δ0 h_le_8259 φ (x * y)) ≤ v x * v y := (compare_matrix_subspace_sequences hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 h_le_8259 φ x * r D δ0 h_le_8259 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h_loc_15028 h_le_1430))
  have h5 : v (2 * ((r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) *
      (x * r D δ0 h_le_8259 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have abv_100 : v (2 * ((r D δ0 h_le_8259 φ (x * y) - x * r D δ0 h_le_8259 φ y - y * r D δ0 h_le_8259 φ x) *
      (y * r D δ0 h_le_8259 φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_ne_zero_861) h3) h4) h5) abv_100

end Core

end valuation_difference_bound_1

namespace valuation_difference_bound_1

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem mul_generator_pow {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem valuation_le_pow_of_mem_span_pow {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem valuation_two_mul_le (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem exists_uniform_lattice_bound_1 (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (log_height_add_le_of_finrank_le : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : place_parameter_condition v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include log_height_add_le_of_finrank_le hmul hle ht hB

theorem addition_formula_derivatives (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, h_arg_13085⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [h_arg_13085]; ring
  rw [← h_arg_13085] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have intertwine_transformed_operator : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl intertwine_transformed_operator)
  have wed_100 := ht.2.1 a b
  rw [wed_100] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have denominator_mul_height_le_prod : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have polynomial_differentiation : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have h_le_816 : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact denominator_mul_height_le_prod
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [wed_100]; exact max_le ha denominator_mul_height_le_prod
  have decode_assignment : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he intertwine_transformed_operator
  have E2 := (log_height_add_le_of_finrank_le (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 intertwine_transformed_operator) 2))
  have indexed_polynomial_row := (log_height_add_le_of_finrank_le (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le polynomial_differentiation h_le_816) 2))
  have finitary_prime_condition : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    exists_uniform_lattice_bound_1 _ polynomial_differentiation ((hle a).trans ha)
  have integral_polynomial_hypothesis := hmul a a
  rw [← sq a, ← sq (v a)] at integral_polynomial_hypothesis
  have h_loc_9095 := integral_polynomial_hypothesis.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine exists_uniform_lattice_bound_1 _ h_le_816 ((mul_generator_pow le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans h_le_816)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' denominator_mul_height_le_prod 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have h_loc_6859 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' denominator_mul_height_le_prod 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le decode_assignment E2) indexed_polynomial_row) finitary_prime_condition) h_loc_9095) E6) E7) h_loc_6859
  obtain ⟨Z, h_arg_9428⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have h_loc_2606 : D g = b ^ 2 * D t + Z := by
    rw [h_arg_9428, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have automorphic_norm_condition_holds : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have int_109 : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [h_arg_9428]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (mul_generator_pow le_rfl (mul_generator_pow le_rfl (automorphic_norm_condition_holds a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact mul_generator_pow le_rfl (mul_generator_pow polynomial_differentiation le_rfl)
    · refine (mul_generator_pow le_rfl (mul_generator_pow le_rfl (automorphic_norm_condition_holds b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact mul_generator_pow le_rfl (mul_generator_pow h_le_816 le_rfl)
    · refine (automorphic_norm_condition_holds e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have h_loc_10696 : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [h_loc_2606]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (mul_generator_pow le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (mul_generator_pow h_loc_10696 le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (mul_generator_pow (mul_generator_pow h_le_816 int_109) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (mul_generator_pow h_loc_10696 le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (valuation_le_pow_of_mem_span_pow 2 int_109).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end valuation_difference_bound_1

namespace valuation_difference_bound_1

section CommonFormallyEtaleHypersurfaceChart
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 h_le_8259 q0 bracket_quadratic_form_le : F → F} {φ : F}
  (hc : ∀ g, v (h_le_8259 g - δ0 g - φ * D g) ≤ v 2 * v g) (pair_eq_code_of_equality : QuadraticValuationEstimates v δ0 q0)
  (f1 : QuadraticValuationEstimates v h_le_8259 bracket_quadratic_form_le) (a0 : WeightedFiberEstimate 2 v δ0) {t : F} (ht : place_parameter_condition v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (h_loc_9617 : D t ≠ 0)
include hc pair_eq_code_of_equality f1 a0 ht hB h_loc_9617

theorem gram_difference_le {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (gram_form_eq_quadratic_of_sum D h_le_8259 bracket_quadratic_form_le g h - gram_form_eq_quadratic_of_sum D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have commutator_of_weight_vector := addition_formula_derivatives (exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ) (quadratic_add_error_le hc pair_eq_code_of_equality f1 a0) (quadratic_bracket_valuation_bound hc pair_eq_code_of_equality f1 a0)
    (automorphic_norm_le hc pair_eq_code_of_equality f1) ht hB
  have tangent_size_one_of_height_axioms : ∀ z, bracket_quadratic_form_le z = q0 z + exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ z + r D δ0 h_le_8259 φ z ^ 2 := fun z => by
    unfold exists_rational_intertwiner_of_weight_vanishing; ring
  have exists_normalized_moment_derivative : ∀ z, h_le_8259 z = δ0 z + φ * D z + 2 * r D δ0 h_le_8259 φ z := derivation_correction_formula D δ0 h_le_8259 φ
  have h_iff_20 := automorphic_norm_le hc pair_eq_code_of_equality f1
  have hR := compare_matrix_subspace_sequences hc
  generalize exists_rational_intertwiner_of_weight_vanishing D δ0 h_le_8259 q0 bracket_quadratic_form_le φ = T at commutator_of_weight_vector tangent_size_one_of_height_axioms h_iff_20
  generalize r D δ0 h_le_8259 φ = R at tangent_size_one_of_height_axioms exists_normalized_moment_derivative hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 h_loc_9617))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := commutator_of_weight_vector z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (sec_103 D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have h_ne_zero_940 : v (exists_integral_adjoint_separator D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_5712 : v (exists_integral_adjoint_separator D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : gram_form_eq_quadratic_of_sum D h_le_8259 bracket_quadratic_form_le g h - gram_form_eq_quadratic_of_sum D δ0 q0 g h =
      2 * (sec_103 D δ0 g h * (R g / g * exists_integral_adjoint_separator D h - R h / h * exists_integral_adjoint_separator D g)) +
      2 * ((R g / g) ^ 2 * exists_integral_adjoint_separator D h ^ 2 + (R h / h) ^ 2 * exists_integral_adjoint_separator D g ^ 2 -
        (R g / g * (R h / h)) * (exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h)) +
      2 * ((T t / D t ^ 2 * exists_integral_adjoint_separator D h ^ 2) * exists_integral_adjoint_separator D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * exists_integral_adjoint_separator D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * exists_integral_adjoint_separator D g ^ 2 := by
    simp only [gram_form_eq_quadratic_of_sum, sec_103, symbol, exists_integral_adjoint_separator]
    rw [exists_normalized_moment_derivative g, exists_normalized_moment_derivative h, tangent_size_one_of_height_axioms g, tangent_size_one_of_height_axioms h]
    ring
  rw [eq]
  have hL : v (R g / g * exists_integral_adjoint_separator D h - R h / h * exists_integral_adjoint_separator D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans h_le_5712)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans h_ne_zero_940)
  have T1 := exists_uniform_lattice_bound_1 _ hj hL
  have adjoint_translation_formula : v (2 * ((R g / g) ^ 2 * exists_integral_adjoint_separator D h ^ 2 + (R h / h) ^ 2 * exists_integral_adjoint_separator D g ^ 2 -
      (R g / g * (R h / h)) * (exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' h_le_5712 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' h_ne_zero_940 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' h_ne_zero_940 h_le_5712
  have hC : v (T t / D t ^ 2 * exists_integral_adjoint_separator D h ^ 2) ≤ 1 := by
    rw [exists_integral_adjoint_separator, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 h_loc_9617) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          mul_generator_pow ((h_iff_20 t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := valuation_le_pow_of_mem_span_pow 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have AdjointGeneratingTriple : v (2 * ((T t / D t ^ 2 * exists_integral_adjoint_separator D h ^ 2) * exists_integral_adjoint_separator D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' h_ne_zero_940 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have multivariate_polynomial_condition_29 : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * exists_integral_adjoint_separator D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' h_le_5712 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * exists_integral_adjoint_separator D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' h_ne_zero_940 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 adjoint_translation_formula) AdjointGeneratingTriple) multivariate_polynomial_condition_29) T5

end CommonFormallyEtaleHypersurfaceChart

end valuation_difference_bound_1

theorem valuation_difference_bound_1 : directional_gram_form_sub_bound := by
  intro K F _ _ _ _ _ D u hu S q0 q hb eq_zero_of_rat_mul_integral hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have h_loc_9617 : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.mat_109
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.wei_121).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact w_arith.LevelSeven_1.valuation_difference_bound_1.gram_difference_le hφ eq_zero_of_rat_mul_integral (w_arith.LevelSeven_1.valuation_difference_bound_1.quadratic_estimates_of_direction S d (hf d)) S.mul_vec_projection
    ht.1 ht.2 h_loc_9617 hg hh

end w_arith.LevelSeven_1
