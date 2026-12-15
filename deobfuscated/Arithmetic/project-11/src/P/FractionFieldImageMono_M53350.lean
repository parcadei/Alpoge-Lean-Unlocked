import P.IsFractionFieldImage_M77875

section

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel.integral_complexity_bound
open ExplicitBounds_1.IntegralPolynomialModel MvPolynomial

section House

variable {X s : ℕ}

private theorem two_le_mul_of_one_le (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem arithmetic_point_zero (hX : 2 ≤ X) (b : ℕ) : arithmetic_point_condition X b (0 : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [two_le_mul_of_one_le hX hr]) b

theorem arithmetic_point_condition_one (hX : 2 ≤ X) (b : ℕ) : arithmetic_point_condition X b (1 : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [two_le_mul_of_one_le hX hr])

theorem arithmetic_point_nat_cast (hX : 2 ≤ X) (n : ℕ) : arithmetic_point_condition X n (n : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_mul_of_one_le hX hr) n

theorem arithmetic_point_of_nat_abs_le {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : arithmetic_point_condition X b (c : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have combined_constant_le : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using combined_constant_le
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : arithmetic_point_stability) (hX : 2 ≤ X)
include hH hX

theorem arithmetic_point_mono {a b : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (hab : a ≤ b) : arithmetic_point_condition X b y :=
  (hH s X a b y y hX).1 h hab

theorem arithmetic_point_neg {b : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X b y) : arithmetic_point_condition X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem arithmetic_point_add {a b : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') :
    arithmetic_point_condition X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem arithmetic_point_mul {a b : ℕ} {y y' : integral_coordinate_family_1 s} (h : arithmetic_point_condition X a y) (h' : arithmetic_point_condition X b y') :
    arithmetic_point_condition X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem arithmetic_point_of_restrict {b : ℕ} {P : integral_parameter_space s} (h : projective_point_field_condition X b P) : arithmetic_point_condition X b (restrict_derivation_to_int P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem arithmetic_point_pow {b : ℕ} {y : integral_coordinate_family_1 s} (h : arithmetic_point_condition X b y) (k : ℕ) : arithmetic_point_condition X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using arithmetic_point_condition_one (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact arithmetic_point_mul hH hX ih h

theorem integral_coordinate_power_sum_bound {ι : Type*} (t : Finset ι) (g : ι → integral_coordinate_family_1 s) {a : ℕ}
    (h : ∀ i ∈ t, arithmetic_point_condition X a (g i)) : arithmetic_point_condition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using arithmetic_point_zero (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine arithmetic_point_mono hH hX (arithmetic_point_add hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : extension_index s}

theorem exists_homogeneous_fraction_1 (hX : 2 ≤ X) {b : ℕ} (y : integral_coordinate_family_1 s) (hy : (y : integral_index_type s) ∈ K)
    (h : arithmetic_point_condition X b y) :
    IsFractionFieldImage X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

theorem zero_is_fraction_field_image (hX : 2 ≤ X) (b : ℕ) : IsFractionFieldImage X b (0 : K) :=
  ⟨0, 1, by simp, by simp, arithmetic_point_zero hX b, arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

theorem fraction_field_image_one (hX : 2 ≤ X) (b : ℕ) : IsFractionFieldImage X b (1 : K) :=
  ⟨1, 1, by simp, by simp, arithmetic_point_condition_one hX b, arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

theorem fraction_field_image_int_cast (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : IsFractionFieldImage X b (c : K) :=
  ⟨c, 1, by simp, by simp, arithmetic_point_of_nat_abs_le c hc, arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

variable (hH : arithmetic_point_stability) (hX : 2 ≤ X)
include hH hX

theorem fraction_field_image_mono_2 {a b : ℕ} {f : K} (h : IsFractionFieldImage X a f) (hab : a ≤ b) : IsFractionFieldImage X b f :=
  let ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  ⟨y, z, hy, hz, arithmetic_point_mono hH hX h_loc_3987 hab, arithmetic_point_mono hH hX h_mem_2001 hab, h_loc_8439, he⟩

theorem fraction_field_image_neg {b : ℕ} {f : K} (h : IsFractionFieldImage X b f) : IsFractionFieldImage X b (-f) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, arithmetic_point_neg hH hX h_loc_3987, h_mem_2001, h_loc_8439, ?_⟩
  push_cast
  linear_combination -he

theorem fraction_representation_mul {a c : ℕ} {f g : K} (h : IsFractionFieldImage X a f) (h' : IsFractionFieldImage X c g) :
    IsFractionFieldImage X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  obtain ⟨y', z', hy', hz', h_loc_2145, h_le_1869, h_loc_8973, lie_bracket_eq_zero_of_ne⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    arithmetic_point_mul hH hX h_loc_3987 h_loc_2145, arithmetic_point_mul hH hX h_mem_2001 h_le_1869, mul_ne_zero h_loc_8439 h_loc_8973, ?_⟩
  push_cast
  linear_combination ((g : integral_index_type s) * z') * he + (y : integral_index_type s) * lie_bracket_eq_zero_of_ne

theorem exists_fraction_add {a c : ℕ} {f g : K} (h : IsFractionFieldImage X a f) (h' : IsFractionFieldImage X c g) :
    IsFractionFieldImage X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  obtain ⟨y', z', hy', hz', h_loc_2145, h_le_1869, h_loc_8973, lie_bracket_eq_zero_of_ne⟩ := h'
  have hnum := arithmetic_point_add hH hX (arithmetic_point_mul hH hX h_loc_3987 h_le_1869) (arithmetic_point_mul hH hX h_mem_2001 h_loc_2145)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, arithmetic_point_mono hH hX (arithmetic_point_mul hH hX h_mem_2001 h_le_1869) (by omega),
    mul_ne_zero h_loc_8439 h_loc_8973, ?_⟩
  push_cast
  linear_combination (z' : integral_index_type s) * he + (z : integral_index_type s) * lie_bracket_eq_zero_of_ne

omit hH in
theorem fraction_field_image_inv {b : ℕ} {f : K} (h : IsFractionFieldImage X b f) : IsFractionFieldImage X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using zero_is_fraction_field_image hX b
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  have hf' : (f : integral_index_type s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, h_loc_8439] at he
  refine ⟨z, y, hz, hy, h_mem_2001, h_loc_3987, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem fraction_field_image_sum {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, IsFractionFieldImage X a (g i)) :
    IsFractionFieldImage X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_is_fraction_field_image (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact fraction_field_image_mono_2 hH hX (exists_fraction_add hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem fraction_field_image_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, IsFractionFieldImage X a (g i)) :
    IsFractionFieldImage X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using fraction_field_image_one (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact fraction_representation_mul hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem fraction_field_image_pow {a : ℕ} {f : K} (h : IsFractionFieldImage X a f) (k : ℕ) : IsFractionFieldImage X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using fraction_field_image_one (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact fraction_representation_mul hH hX ih h

theorem fraction_field_image_unit_smul {a : ℕ} {f : K} (h : IsFractionFieldImage X a f) (u : ℤˣ) : IsFractionFieldImage X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using fraction_field_image_neg hH hX h

end Fraction

end ExplicitBounds_1.IntegralPolynomialModel.integral_complexity_bound
