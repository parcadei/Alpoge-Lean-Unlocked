import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_polynomial_condition_holds_2

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_lex_coordinates_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (eta_100 x) (-sum_109 x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, eta_100, sum_109]

theorem value_mk_ne_zero (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem compatible_correspondences_mul (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem exists_inverse_conjugate_lattice (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem mem_level_of_galois_compatibility (a : ℝ) (b : ℤ) : sum_109 (mk a b) = -b := by simp [mk, sum_109]
theorem lex_real_part_of_pair (a : ℝ) (b : ℤ) : eta_100 (mk a b) = a := by simp [mk, eta_100]

theorem exists_subobject_with_dyadic_bound (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem one_eq_mk_zero : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem order_one_of_is_big_o : sum_109 1 = 0 := by rw [one_eq_mk_zero, mem_level_of_galois_compatibility]; rfl
theorem multiplier_one : eta_100 1 = 0 := by rw [one_eq_mk_zero, lex_real_part_of_pair]

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy, compatible_correspondences_mul, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]; ring

theorem sum_104 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  rw [eq_lex_coordinates_of_ne_zero hx, exists_inverse_conjugate_lattice, mem_level_of_galois_compatibility, mem_level_of_galois_compatibility]

theorem sum_compl_coordinates_map_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x / y) = sum_109 x - sum_109 y := by
  rw [div_eq_mul_inv, mul_103 hx (inv_ne_zero hy), sum_104 hy]; ring

theorem sum_compl_coordinates_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ, mul_103 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem order_prod_1 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    sum_109 (∏ i ∈ s, f i) = ∑ i ∈ s, sum_109 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [order_one_of_is_big_o]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_103 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem valuation_le_iff_inv_mul_mem_comap {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x) := by
  conv_lhs => rw [eq_lex_coordinates_of_ne_zero hx, eq_lex_coordinates_of_ne_zero hy]
  rw [exists_subobject_with_dyadic_bound]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem norm_lt_one_iff_mem_of_fraction {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ eta_100 x < eta_100 y ∨ (eta_100 x = eta_100 y ∧ sum_109 y < sum_109 x) := by
  rw [← not_le, valuation_le_iff_inv_mul_mem_comap hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 x) (eta_100 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h_loc_21736, h2'⟩) <;> linarith

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)

theorem base_value_eq_mk_level {g : F} (hg : g ≠ 0) : S.wei_121 g = mk (eta_100 (S.wei_121 g)) 0 := by
  conv_lhs => rw [eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.sum_compl_eq_zero_1]; rfl

theorem base_level_comparison {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.wei_121 x < S.wei_121 y ↔ eta_100 (S.wei_121 x) < eta_100 (S.wei_121 y) := by
  rw [norm_lt_one_iff_mem_of_fraction ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  simp

theorem base_level_eq_zero {x : F} (hx : x ≠ 0) : S.wei_121 x = 1 ↔ eta_100 (S.wei_121 x) = 0 := by
  constructor
  · intro h; rw [h, multiplier_one]
  · intro h; rw [base_value_eq_mk_level S hx, h, one_eq_mk_zero]

theorem directional_strict_mono_2 {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [base_level_comparison S hx hy] at h
  rw [norm_lt_one_iff_mem_of_fraction ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem directional_order_eq {x y : F} (h : S.wei_121 (x - y) < S.wei_121 y) (d : S.Dir) :
    sum_109 (S.w d x) = sum_109 (S.w d y) := by
  have := directional_strict_mono_2 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem directional_le_one_iff_order_nonneg {g : F} (hg : S.wei_121 g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ sum_109 (S.w d g) := by
  have symmetric_shear_conjugation : g ≠ 0 := by rintro rfl; simp at hg
  rw [valuation_le_iff_inv_mul_mem_comap ((Valuation.ne_zero_iff _).mpr symmetric_shear_conjugation) one_ne_zero, order_one_of_is_big_o, multiplier_one, S.size, hg, multiplier_one]
  simp

theorem directional_lt_one_iff_order_pos {g : F} (hg : S.wei_121 g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < sum_109 (S.w d g) := by
  have symmetric_shear_conjugation : g ≠ 0 := by rintro rfl; simp at hg
  rw [norm_lt_one_iff_mem_of_fraction ((Valuation.ne_zero_iff _).mpr symmetric_shear_conjugation) one_ne_zero, order_one_of_is_big_o, multiplier_one, S.size, hg, multiplier_one]
  simp

theorem directional_constant_le_one {c : K} (hc : S.wei_121 (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : eta_100 (S.wei_121 (algebraMap K F c)) ≤ 0 := by
    rw [valuation_le_iff_inv_mul_mem_comap ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, multiplier_one] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [valuation_le_iff_inv_mul_mem_comap ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, multiplier_one, order_one_of_is_big_o, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem directional_algebra_map_eq_one {c : K} (hc : S.wei_121 (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, multiplier_one, one_eq_mk_zero]; rfl

theorem directional_constant_lt {g : F} (hg : S.wei_121 g = 1) {d : S.Dir} (hd : sum_109 (S.w d g) < 0) {c : K}
    (hc : S.wei_121 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, directional_le_one_iff_order_nonneg S hg]; omega
  exact lt_of_le_of_lt (directional_constant_le_one S hc d) h1

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

theorem exists_power_sum_representation (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o h_loc_16357 : ℤ) (mul_vec_mem_ideal_1 : Fin r → ℤ) (h_loc_23654 : o < 0 → ∀ i, mul_vec_mem_ideal_1 i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ mul_vec_mem_ideal_1 i)
    (huniq : ∀ i j, 0 < mul_vec_mem_ideal_1 i → 0 < mul_vec_mem_ideal_1 j → i = j) (c1 : o - 1 ≤ h_loc_16357) (c2 : 0 ≤ o → 0 ≤ h_loc_16357)
    (curve_point_vanishing_of_fiber_hypotheses : X → o ≤ h_loc_16357) (h_arg_194 : ∀ i, mul_vec_mem_ideal_1 i - 1 ≤ h_loc_16357) (h_arg_11720 : X → ∀ i, mul_vec_mem_ideal_1 i ≤ h_loc_16357)
    (exists_monic_division_degree_bound : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < mul_vec_mem_ideal_1 i → (k i : ℤ) ∣ mul_vec_mem_ideal_1 i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (mul_vec_mem_ideal_1 i) : ℤ) : ℚ) / k i ≤ ((h_loc_16357 - ∑ i, mul_vec_mem_ideal_1 i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have h_loc_16264 := h_loc_23654 ho
    have int_109 : ∀ i, ((max 0 (mul_vec_mem_ideal_1 i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [h_loc_16264 i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => int_109 i)]
    simp only [h_loc_16264, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := curve_point_vanishing_of_fiber_hypotheses hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ h_loc_16357 := by exact_mod_cast curve_point_vanishing_of_fiber_hypotheses hX
      nlinarith
    · have hd := (exists_monic_division_degree_bound hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ h_loc_16357 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < mul_vec_mem_ideal_1 i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → mul_vec_mem_ideal_1 j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, mul_vec_mem_ideal_1 j = mul_vec_mem_ideal_1 i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (mul_vec_mem_ideal_1 j) : ℤ) : ℚ) / k j = (mul_vec_mem_ideal_1 i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have h_le_5788 : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (mul_vec_mem_ideal_1 i : ℚ) ≤ h_loc_16357 := by exact_mod_cast h_arg_11720 hX i
        have : (0 : ℚ) ≤ (mul_vec_mem_ideal_1 i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) h_le_5788.le
        linarith
      · have hd := (exists_monic_division_degree_bound hX).2 i hi
        have hle : (k i : ℤ) ≤ mul_vec_mem_ideal_1 i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (mul_vec_mem_ideal_1 i : ℚ) / k i := by
          rw [le_div_iff₀ h_le_5788, one_mul]; exact_mod_cast hle
        have : (mul_vec_mem_ideal_1 i : ℚ) - 1 ≤ h_loc_16357 := by exact_mod_cast h_arg_194 i
        linarith
    · push Not at hex
      have h0 : ∀ i, mul_vec_mem_ideal_1 i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

theorem balanced_direction_estimate {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (has_matrix_derivative_at_ratio : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (int_109 : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have h_le_1119 : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) has_matrix_derivative_at_ratio)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, int_109]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => exists_ad_nilpotent_eigenvector_of_row_pairings d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos h_le_1119 this
  linarith

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)

def direction_set_condition (X : Set S.Dir) (t : F) : Prop := FinitelyIndexedField S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t) →
    ∀ d, sum_109 (S.w d g) - 1 ≤ sum_109 (S.w d (D g)) ∧ (0 ≤ sum_109 (S.w d g) → 0 ≤ sum_109 (S.w d (D g))) ∧
      (d ∈ X → sum_109 (S.w d g) ≤ sum_109 (S.w d (D g)))

theorem base_sub_constant_eq_one {g : F} (hg : S.wei_121 g = 1) {d0 : S.Dir} (has_matrix_derivative_at_ratio : sum_109 (S.w d0 g) < 0) {c : K}
    (hc : S.wei_121 (algebraMap K F c) ≤ 1) : S.wei_121 (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact directional_constant_lt S hg has_matrix_derivative_at_ratio hc
  have symmetric_shear_conjugation : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, sum_109] at has_matrix_derivative_at_ratio; simp at has_matrix_derivative_at_ratio
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact symmetric_shear_conjugation e.symm
  rw [base_level_eq_zero S h0, ← S.size d0, e, S.size, hg, multiplier_one]

theorem exists_quartic_duplication_matrix (X : Set S.Dir) {t : F} (hT : direction_set_condition S X t) {g : F} (hg : S.wei_121 g = 1) {d0 : S.Dir}
    (has_matrix_derivative_at_ratio : sum_109 (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.wei_121 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.wei_121 (algebraMap K F (c i - c j)) = 1)
    (height_ratio_le : ∀ d, d ∉ X → (sum_109 (S.w d g) < 0 → (l : ℤ) ∣ sum_109 (S.w d g)) ∧ ∀ i,
      0 < sum_109 (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ sum_109 (S.w d (g - algebraMap K F (c i))))
    (h_exists_82 : S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, h_arg_11981⟩ := hT
  have symmetric_shear_conjugation : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have h_loc_8001 : ∀ i, S.wei_121 (gi i) = 1 := fun i => base_sub_constant_eq_one S hg has_matrix_derivative_at_ratio (hc i).1
  have h_ne_zero_815 : ∀ i, gi i ≠ 0 := fun i h => by have := h_loc_8001 i; rw [h] at this; simp at this
  have h_loc_2003 : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have h_loc_22449 : S.wei_121 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_ne_zero_430 : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at h_exists_82; exact h_loc_22449 h_exists_82.symm
  have cg := h_arg_11981 g symmetric_shear_conjugation h_exists_82
  have h_le_7971 : ∀ i d, sum_109 (S.w d (gi i)) - 1 ≤ sum_109 (S.w d (D g)) ∧
      (0 ≤ sum_109 (S.w d (gi i)) → 0 ≤ sum_109 (S.w d (D g))) ∧
      (d ∈ X → sum_109 (S.w d (gi i)) ≤ sum_109 (S.w d (D g))) := fun i d => by
    have := h_arg_11981 (gi i) (h_ne_zero_815 i) (by rw [h_loc_2003 i, h_loc_8001 i, ← hg]; exact h_exists_82) d
    rwa [h_loc_2003 i] at this
  set h := D g / ∏ i, gi i with hh
  have exi_148 : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_ne_zero_815 i
  have h0 : h ≠ 0 := div_ne_zero h_ne_zero_430 exi_148
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have h_le_5712 : ∀ d, sum_109 (S.w d h) = sum_109 (S.w d (D g)) - ∑ i, sum_109 (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, sum_compl_coordinates_map_div (nz d h_ne_zero_430) (nz d exi_148), map_prod, order_prod_1 _ _ fun i => nz d (h_ne_zero_815 i)]
  have pole : ∀ d, sum_109 (S.w d g) < 0 → ∀ i, sum_109 (S.w d (gi i)) = sum_109 (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact directional_constant_lt S hg hd (hc i).1
  have h_le_2077 : ∀ d, 0 ≤ sum_109 (S.w d g) → ∀ i, 0 ≤ sum_109 (S.w d (gi i)) := by
    intro d hd i
    rw [← directional_le_one_iff_order_nonneg S (h_loc_8001 i)]
    have h1 := (directional_le_one_iff_order_nonneg S hg d).mpr hd
    have h2 := directional_constant_le_one S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < sum_109 (S.w d (gi i)) → 0 < sum_109 (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← directional_lt_one_iff_order_pos S (h_loc_8001 i)] at hi
    rw [← directional_lt_one_iff_order_pos S (h_loc_8001 j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := directional_algebra_map_eq_one S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have h_le_5 : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, sum_109 (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | sum_109 (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (sum_109 (S.w d (gi i))) = sum_109 (S.w d (gi i)) + max 0 (-sum_109 (S.w d g)) := by
    intro d i
    rcases lt_or_ge (sum_109 (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := h_le_2077 d ho i; omega
  have h_mem_1019 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show sum_109 (S.w d0 g) ≠ 0 by omega))
  refine balanced_direction_estimate s r k l (fun d => ((max 0 (-sum_109 (S.w d g)) : ℤ) : ℚ)) (fun d => (sum_109 (S.w d h) : ℚ))
    (fun i d => ((max 0 (sum_109 (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 h_mem_1019 (by exact_mod_cast (show 0 < max 0 (-sum_109 (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (sum_109 (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := exists_power_sum_representation r k l kpos h_le_5 (d ∈ X) (sum_109 (S.w d g)) (sum_109 (S.w d (D g)))
      (fun i => sum_109 (S.w d (gi i))) (pole d) (h_le_2077 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (h_le_7971 i d).1) (fun hX i => (h_le_7971 i d).2.2 hX) (fun hX => height_ratio_le d hX)
    rw [← h_le_5712 d] at this
    exact this

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

theorem odd_dvd_of_dvd_twice {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem le_one_of_sq_le_one {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem eq_one_of_square_eq_one {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (le_one_of_sq_le_one h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)

theorem direction_weight_lt_one : S.wei_121 (2 : F) < 1 := by
  have := S.small; simpa using this

theorem base_two_mul_lt_one {x : F} (hx : S.wei_121 x ≤ 1) : S.wei_121 (2 * x) < 1 := by
  rw [map_mul]
  calc S.wei_121 2 * S.wei_121 x ≤ S.wei_121 2 * 1 := mul_le_mul_right hx _
    _ = S.wei_121 2 := mul_one _
    _ < 1 := direction_weight_lt_one S

theorem permutation_cycle_constraint {X : Set S.Dir} {t : F} (hT : direction_set_condition S X t) {g : F} (hg : S.wei_121 g = 1)
    (hna : S.wei_121 (D g * t) ≠ S.wei_121 g * S.wei_121 (D t)) : ∃ a, S.wei_121 (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, h_le_3096⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (direction_weight_lt_one S)
  set e := g - a ^ 2 - t * b ^ 2 with h_arg_13085
  have hs1 : S.wei_121 (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [h_arg_13085]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have polynomial_differentiation : S.wei_121 a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.wei_121 t * S.wei_121 b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have harnack_imaginary_part := le_one_of_sq_le_one polynomial_differentiation
  have vanish_of_mul_vec_eq_zero : S.wei_121 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_lt_650 : 0 < S.wei_121 (D t) := zero_lt_iff.mpr vanish_of_mul_vec_eq_zero
  have denominator_mul_height_le_prod : S.wei_121 (t * b ^ 2) < 1 := by
    by_contra has_independent_restrictions
    have h1 : S.wei_121 (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at has_independent_restrictions ⊢; exact le_antisymm hb2 (not_lt.mp has_independent_restrictions)
    apply hna
    rw [hg, one_mul]
    have h_loc_2606 : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [h_arg_13085]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [h_loc_2606, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have h_le_6101 : ∀ y : Γ, y ≤ S.wei_121 2 * S.wei_121 (D t) → y < S.wei_121 (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.wei_121 2 * S.wei_121 (D t) < 1 * S.wei_121 (D t) := mul_lt_mul_of_pos_right (direction_weight_lt_one S) h_lt_650
          _ = S.wei_121 (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.wei_121 (D e * t) ≤ S.wei_121 e * S.wei_121 (D t) := h_le_3096 e
        _ < 1 * S.wei_121 (D t) := mul_lt_mul_of_pos_right he1 h_lt_650
        _ = S.wei_121 (D t) := one_mul _
    · apply h_le_6101
      rw [map_mul, map_mul]
      calc S.wei_121 2 * S.wei_121 a * S.wei_121 (D a * t) ≤ S.wei_121 2 * S.wei_121 a * (S.wei_121 a * S.wei_121 (D t)) :=
            mul_le_mul_right (h_le_3096 a) _
        _ = S.wei_121 2 * (S.wei_121 a ^ 2 * S.wei_121 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.wei_121 2 * (1 * S.wei_121 (D t)) := mul_le_mul_right (mul_le_mul_left polynomial_differentiation _) _
        _ = S.wei_121 2 * S.wei_121 (D t) := by rw [one_mul]
    · apply h_le_6101
      rw [map_mul, map_mul, map_mul]
      calc S.wei_121 2 * (S.wei_121 t * S.wei_121 b) * S.wei_121 (D b * t) ≤
            S.wei_121 2 * (S.wei_121 t * S.wei_121 b) * (S.wei_121 b * S.wei_121 (D t)) := mul_le_mul_right (h_le_3096 b) _
        _ = S.wei_121 2 * ((S.wei_121 t * S.wei_121 b ^ 2) * S.wei_121 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.wei_121 2 * (1 * S.wei_121 (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.wei_121 2 * S.wei_121 (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [h_arg_13085]; ring]
  exact Valuation.map_add_lt _ he1 denominator_mul_height_le_prod

end valuation_polynomial_condition_holds_2

namespace valuation_polynomial_condition_holds_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)

theorem directional_order_eq_twice {x y : F} (hx : S.wei_121 x = 1) (h : S.wei_121 (x - y ^ 2) < 1) :
    S.wei_121 y = 1 ∧ ∀ d, sum_109 (S.w d x) = 2 * sum_109 (S.w d y) := by
  have h2 : S.wei_121 (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have mixed_anticommutator_eq_scaled_delta : S.wei_121 y = 1 := eq_one_of_square_eq_one (by rw [← map_pow]; exact h2)
  have frame_residual : y ≠ 0 := by rintro rfl; simp at mixed_anticommutator_eq_scaled_delta
  refine ⟨mixed_anticommutator_eq_scaled_delta, fun d => ?_⟩
  rw [directional_order_eq S (by rw [h2]; exact h) d, map_pow,
    sum_compl_coordinates_pow ((Valuation.ne_zero_iff _).mpr frame_residual) 2]
  push_cast; ring

theorem valuation_square_remainder_lt_one {a A g : F} (hA : S.wei_121 A ≤ 1) (ha : S.wei_121 a ≤ 1) (hga : S.wei_121 (g - a ^ 2) < 1) :
    S.wei_121 (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (base_two_mul_lt_one S ?_)
  rw [map_mul]
  calc S.wei_121 A * S.wei_121 (a - A) ≤ S.wei_121 A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.wei_121 A := mul_one _
    _ ≤ 1 := hA

theorem valuation_sub_eq_one_of_sq_sub {B C : F} (hB : S.wei_121 B ≤ 1) (hC : S.wei_121 C ≤ 1) (h : S.wei_121 (B ^ 2 - C ^ 2) = 1) :
    S.wei_121 (B - C) = 1 := by
  apply eq_one_of_square_eq_one
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine base_two_mul_lt_one S ?_
  rw [map_mul]
  calc S.wei_121 C * S.wei_121 (C - B) ≤ S.wei_121 C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.wei_121 C := mul_one _
    _ ≤ 1 := hC

theorem algebraic_independent_of_adjoin_eq_top [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : direction_set_condition S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.wei_121 g = 1 → sum_109 (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.wei_121 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.wei_121 (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (sum_109 (S.w d g) < 0 → (l : ℤ) ∣ sum_109 (S.w d g)) ∧ ∀ i,
      0 < sum_109 (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ sum_109 (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn padic_norm_nat_cast_pos hc height_ratio_le
  by_cases h_exists_82 : S.wei_121 (D g * t) = S.wei_121 g * S.wei_121 (D t)
  · exact exists_quartic_duplication_matrix S X hT hg (d0 := d0) (by omega) c k l hk hl hc height_ratio_le h_exists_82
  obtain ⟨a, ha⟩ := permutation_cycle_constraint S hT hg h_exists_82
  obtain ⟨a1, hga⟩ := directional_order_eq_twice S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have h_loc_13737 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.wei_121 (algebraMap K F (s i)) ≤ 1 := fun i =>
    le_one_of_sq_le_one (by rw [← map_pow, ← h_loc_13737]; exact (hc i).1)
  have mem_bot_of_is_algebraic : ∀ i d, sum_109 (S.w d (g - algebraMap K F (c i))) =
      2 * sum_109 (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := base_sub_constant_eq_one S hg (show sum_109 (S.w d0 g) < 0 by omega) (hc i).1
    rw [h_loc_13737 i] at hu ⊢
    exact (directional_order_eq_twice S hu (valuation_square_remainder_lt_one S (hA1 i) a1.le ha)).2 d
  have hm : sum_109 (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply valuation_sub_eq_one_of_sq_sub S (hA1 i) (hA1 j)
    rw [← h_loc_13737, ← h_loc_13737, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := height_ratio_le d hd
    refine ⟨fun hneg => odd_dvd_of_dvd_twice hl ?_, fun i hpos => odd_dvd_of_dvd_twice (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← mem_bot_of_is_algebraic i d]; exact h2 i (by rw [mem_bot_of_is_algebraic i d]; omega)

end valuation_polynomial_condition_holds_2

theorem valuation_polynomial_condition_holds_2 : field_point_valuation_polynomial_condition := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ height_ratio_le
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, has_matrix_derivative_at_ratio⟩ : ∃ d0, sum_109 (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (valuation_polynomial_condition_holds_2.directional_le_one_iff_order_nonneg S hg d).mpr (h d)
    exact hnc a ha
  exact valuation_polynomial_condition_holds_2.algebraic_independent_of_adjoin_eq_top S X hT k l hk hl d0 (-sum_109 (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    height_ratio_le

end w_arith.LevelSeven_1
