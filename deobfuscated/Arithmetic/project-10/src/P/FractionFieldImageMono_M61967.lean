module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.IntegralSubfields
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 MvPolynomial

section House
variable {X s : ℕ}

theorem two_le_mul_of_one_le (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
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
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_mul_of_one_le hX hr) n

theorem arithmetic_point_of_nat_abs_le {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : arithmetic_point_condition X b (c : integral_coordinate_family_1 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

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

theorem integral_coordinate_power_sum_bound {ι : Type*} (t : Finset ι) (g : ι → integral_coordinate_family_1 s) {a : ℕ} (h : ∀ i ∈ t, arithmetic_point_condition X a (g i)) :
    arithmetic_point_condition X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using arithmetic_point_zero (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := arithmetic_point_add hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact arithmetic_point_mono hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : extension_index s}

theorem exists_homogeneous_fraction_1 (hX : 2 ≤ X) {b : ℕ} (y : integral_coordinate_family_1 s) (hy : (y : integral_index_type s) ∈ K) (h : arithmetic_point_condition X b y) :
    IsFractionFieldImage X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

theorem zero_is_fraction_field_image (hX : 2 ≤ X) (b : ℕ) : IsFractionFieldImage X b (0 : K) :=
  ⟨0, 1, by simp, by simp, arithmetic_point_zero hX b, arithmetic_point_condition_one hX b, one_ne_zero,
    by simp⟩

theorem fraction_field_image_one (hX : 2 ≤ X) (b : ℕ) : IsFractionFieldImage X b (1 : K) :=
  ⟨1, 1, by simp, by simp, arithmetic_point_condition_one hX b, arithmetic_point_condition_one hX b, one_ne_zero,
    by simp⟩

theorem fraction_field_image_int_cast (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : IsFractionFieldImage X b (c : K) :=
  ⟨(c : integral_coordinate_family_1 s), 1, by simp, by simp, arithmetic_point_of_nat_abs_le c hc,
    arithmetic_point_condition_one hX b, one_ne_zero, by simp⟩

variable (hH : arithmetic_point_stability) (hX : 2 ≤ X)
include hH hX

theorem fraction_field_image_mono_2 {a b : ℕ} {f : K} (h : IsFractionFieldImage X a f) (hab : a ≤ b) : IsFractionFieldImage X b f := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  exact ⟨y, z, hy, hz, arithmetic_point_mono hH hX h_loc_3987 hab, arithmetic_point_mono hH hX h_mem_2001 hab, h_loc_8439, he⟩

theorem fraction_field_image_neg {b : ℕ} {f : K} (h : IsFractionFieldImage X b f) : IsFractionFieldImage X b (-f) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, arithmetic_point_neg hH hX h_loc_3987, h_mem_2001, h_loc_8439, ?_⟩
  push_cast
  linear_combination -he

theorem fraction_representation_mul {a c : ℕ} {f g : K} (h : IsFractionFieldImage X a f) (h' : IsFractionFieldImage X c g) : IsFractionFieldImage X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  obtain ⟨y', z', hy', hz', h_loc_2145, h_le_1869, h_loc_8973, lie_bracket_eq_zero_of_ne⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    arithmetic_point_mul hH hX h_loc_3987 h_loc_2145, arithmetic_point_mul hH hX h_mem_2001 h_le_1869, mul_ne_zero h_loc_8439 h_loc_8973, ?_⟩
  push_cast
  linear_combination ((g : integral_index_type s) * (z' : integral_index_type s)) * he + (y : integral_index_type s) * lie_bracket_eq_zero_of_ne

theorem exists_fraction_add {a c : ℕ} {f g : K} (h : IsFractionFieldImage X a f) (h' : IsFractionFieldImage X c g) : IsFractionFieldImage X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  obtain ⟨y', z', hy', hz', h_loc_2145, h_le_1869, h_loc_8973, lie_bracket_eq_zero_of_ne⟩ := h'
  have h1 : arithmetic_point_condition X (a + c) (y * z') := arithmetic_point_mul hH hX h_loc_3987 h_le_1869
  have h2 : arithmetic_point_condition X (a + c) (y' * z) := by rw [add_comm]; exact arithmetic_point_mul hH hX h_loc_2145 h_mem_2001
  have h3 := arithmetic_point_add hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, arithmetic_point_mono hH hX (arithmetic_point_mul hH hX h_mem_2001 h_le_1869) (by omega),
    mul_ne_zero h_loc_8439 h_loc_8973, ?_⟩
  push_cast
  linear_combination (z' : integral_index_type s) * he + (z : integral_index_type s) * lie_bracket_eq_zero_of_ne

omit hH in
theorem fraction_field_image_inv {b : ℕ} {f : K} (h : IsFractionFieldImage X b f) : IsFractionFieldImage X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact zero_is_fraction_field_image hX b
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  have hf' : (f : integral_index_type s) ≠ 0 := by simpa using hf
  have hz' : (z : integral_index_type s) ≠ 0 := by simpa using h_loc_8439
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, h_mem_2001, h_loc_3987, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem fraction_field_image_sum {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, IsFractionFieldImage X a (g i)) :
    IsFractionFieldImage X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_is_fraction_field_image (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := exists_fraction_add hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact fraction_field_image_mono_2 hH hX this (le_of_eq (by ring))

theorem fraction_field_image_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, IsFractionFieldImage X a (g i)) :
    IsFractionFieldImage X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using fraction_field_image_one (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := fraction_representation_mul hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact fraction_field_image_mono_2 hH hX this (le_of_eq (by ring))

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

section Deriv
variable {s : ℕ}

abbrev polynomial_to_rational_map (K : extension_index s) : integral_parameter_space s →+* K :=
  (algebraMap (extension_index_2 s) K).comp (algebraMap (integral_parameter_space s) (extension_index_2 s))

theorem coe_integral_parameter_eq_restriction (K : extension_index s) (c : integral_parameter_space s) :
    ((polynomial_to_rational_map K c : K) : integral_index_type s) = ((restrict_derivation_to_int c : integral_coordinate_family_1 s) : integral_index_type s) := rfl

theorem deriv_integral_parameter_eq_pderiv (projective_scalar_extension : intermediate_integrality_condition) {K : extension_index s} (𝒟 : CoordinateDerivations K) (i : Fin s) (c : integral_parameter_space s) :
    𝒟.D i (polynomial_to_rational_map K c) = polynomial_to_rational_map K (pderiv i c) := by
  have hψ : ∀ c : integral_parameter_space s, aeval (extension_index_element K) c = polynomial_to_rational_map K c := by
    intro c
    have : (aeval (extension_index_element K) : integral_parameter_space s →ₐ[ℤ] K).toRingHom = polynomial_to_rational_map K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (extension_index_element K) : integral_parameter_space s →ₐ[ℤ] K).toRingHom.comp C) ((polynomial_to_rational_map K).comp C)) r
      · show aeval (extension_index_element K) (MvPolynomial.X j) = polynomial_to_rational_map K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, projective_scalar_extension K (Fin s) (𝒟.D i) (extension_index_element K) c]
  simp [𝒟.coord]

def integral_coordinate_bound_1 (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem integral_coordinate_bound_of_finrank_le (hH : arithmetic_point_stability) (hS : intermediate_field_integrality_2) (hM : integral_extension_condition_61) (projective_scalar_extension : intermediate_integrality_condition)
    {X b N : ℕ} (hX : 2 ≤ X) {K : extension_index s} [FiniteDimensional (extension_index_2 s) K] (𝒟 : CoordinateDerivations K) (i : Fin s)
    (hN : Module.finrank (extension_index_2 s) K ≤ N) (y : integral_coordinate_family_1 s) (hy : (y : integral_index_type s) ∈ K) (h_loc_3987 : arithmetic_point_condition X b y) :
    IsFractionFieldImage X (integral_coordinate_bound_1 N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨eval2_smul_of_is_homogeneous, exists_weighted_homogeneous_monic_relation, -⟩ := hM X b N s K y hy hX hN h_loc_3987
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (integral_parameter_space s) y := ⟨_, rfl⟩
  rw [← hm] at eval2_smul_of_is_homogeneous exists_weighted_homogeneous_monic_relation
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at exists_weighted_homogeneous_monic_relation
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at eval2_smul_of_is_homogeneous
  obtain ⟨Y, h_exists_169⟩ : ∃ Y : K, (Y : integral_index_type s) = y := ⟨⟨y, hy⟩, rfl⟩
  have h_loc_2679 : (⟨y, hy⟩ : K) = Y := Subtype.ext h_exists_169.symm
  rw [h_loc_2679]
  have hv1 : ∀ c : integral_parameter_space s, K.val (polynomial_to_rational_map K c) = (integral_coordinate_family_1 s).val (restrict_derivation_to_int c) := fun _ => rfl
  have polynomial_span_condition_holds : K.val Y = (integral_coordinate_family_1 s).val y := h_exists_169
  have hint : IsIntegral (integral_parameter_space s) y := integralClosure.isIntegral y
  have scaled_root_bound : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (integral_parameter_space s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have has_deriv_at_radial_eval : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have h_loc_5832 : IsIntegral (integral_parameter_space s) (y : integral_index_type s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (extension_index_2 s) h_loc_5832
    have heq : minpoly (integral_parameter_space s) (y : integral_index_type s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (extension_index_2 s) (y : integral_index_type s)).Separable :=
      (minpoly.irreducible h_loc_5832.tower_top).separable
    have eva_108 := hsep.aeval_derivative_ne_zero (minpoly.aeval (extension_index_2 s) (y : integral_index_type s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at eva_108
    intro h0
    apply eva_108
    have := Polynomial.aeval_algebraMap_apply (integral_index_type s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have h_loc_544 : ∑ k ∈ Finset.range (n + 1), polynomial_to_rational_map K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (integral_coordinate_family_1 s).val scaled_root_bound
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, polynomial_span_condition_holds]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), polynomial_to_rational_map K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), polynomial_to_rational_map K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * polynomial_to_rational_map K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_integral_parameter_eq_pderiv projective_scalar_extension]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h_loc_544, map_zero] at hD
  have h_loc_16862 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, restrict_derivation_to_int (m.coeff (k + 1)) * ((k + 1 : ℕ) : integral_coordinate_family_1 s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)),
      map_natCast (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)), map_one (algebraMap (integral_parameter_space s) (integral_coordinate_family_1 s)), Nat.cast_succ]
  have hA : (integral_coordinate_family_1 s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), polynomial_to_rational_map K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [h_loc_16862, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, polynomial_span_condition_holds]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : integral_coordinate_family_1 s, B = ∑ k ∈ Finset.range (n + 1), restrict_derivation_to_int (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (integral_coordinate_family_1 s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * polynomial_to_rational_map K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, polynomial_span_condition_holds]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have h_le_1613 : arithmetic_point_condition X (integral_coordinate_bound_1 N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [h_loc_16862]
    have h_loc_5629 : ∀ k ∈ Finset.range n,
        arithmetic_point_condition X (e + N + N * b) (restrict_derivation_to_int (m.coeff (k + 1)) * ((k + 1 : ℕ) : integral_coordinate_family_1 s) * y ^ k) := by
      intro k analytic_bound_of_normalizer_reduction
      have h_loc_21313 : k + 1 ≤ N := by have := Finset.mem_range.mp analytic_bound_of_normalizer_reduction; omega
      have h1 := arithmetic_point_of_restrict hH hX (eval2_smul_of_is_homogeneous.2 (k + 1))
      have h2 : arithmetic_point_condition X N ((k + 1 : ℕ) : integral_coordinate_family_1 s) := arithmetic_point_mono hH hX (arithmetic_point_nat_cast hX (k + 1)) h_loc_21313
      have h3 : arithmetic_point_condition X (N * b) (y ^ k) :=
        arithmetic_point_mono hH hX (arithmetic_point_pow hH hX h_loc_3987 k) (Nat.mul_le_mul_right b (by omega))
      exact arithmetic_point_mul hH hX (arithmetic_point_mul hH hX h1 h2) h3
    have := integral_coordinate_power_sum_bound hH hX _ _ h_loc_5629
    refine arithmetic_point_mono hH hX this ?_
    rw [Finset.card_range, integral_coordinate_bound_1, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_lt_921 : arithmetic_point_condition X (integral_coordinate_bound_1 N b s) (-B) := by
    refine arithmetic_point_neg hH hX ?_
    rw [hB]
    have h_loc_5629 : ∀ k ∈ Finset.range (n + 1),
        arithmetic_point_condition X (2 * e + N * b) (restrict_derivation_to_int (pderiv i (m.coeff k)) * y ^ k) := by
      intro k analytic_bound_of_normalizer_reduction
      have h1 := arithmetic_point_of_restrict hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (eval2_smul_of_is_homogeneous.2 k))
      have h3 : arithmetic_point_condition X (N * b) (y ^ k) :=
        arithmetic_point_mono hH hX (arithmetic_point_pow hH hX h_loc_3987 k) (Nat.mul_le_mul_right b (hk k analytic_bound_of_normalizer_reduction))
      exact arithmetic_point_mul hH hX h1 h3
    have := integral_coordinate_power_sum_bound hH hX _ _ h_loc_5629
    refine arithmetic_point_mono hH hX this ?_
    rw [Finset.card_range, integral_coordinate_bound_1, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, h_lt_921, h_le_1613, has_deriv_at_radial_eval, ?_⟩
  · show (integral_coordinate_family_1 s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (integral_coordinate_family_1 s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (integral_coordinate_family_1 s).val _ = (integral_coordinate_family_1 s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def integral_coordinate_budget (b : ℕ) : ℕ := 4 * b + 2 * integral_coordinate_bound_1 b b b + 1

theorem coordinate_derivation_bound_1 (hH : arithmetic_point_stability) (hS : intermediate_field_integrality_2) (hM : integral_extension_condition_61) (projective_scalar_extension : intermediate_integrality_condition)
    {X b : ℕ} (hX : 2 ≤ X) {K : extension_index s} [FiniteDimensional (extension_index_2 s) K] (𝒟 : CoordinateDerivations K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (extension_index_2 s) K ≤ b) {f : K} (h : IsFractionFieldImage X b f) :
    IsFractionFieldImage X (integral_coordinate_budget b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, h_loc_3987, h_mem_2001, h_loc_8439, he⟩ := h
  have hz' : (z : integral_index_type s) ≠ 0 := by simpa using h_loc_8439
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : integral_index_type s) = (y : integral_index_type s) * (z : integral_index_type s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := exists_homogeneous_fraction_1 (K := K) hX y hy h_loc_3987
  have h_loc_5685 := fraction_field_image_inv hX (exists_homogeneous_fraction_1 (K := K) hX z hz h_mem_2001)
  have h_loc_1524 := integral_coordinate_bound_of_finrank_le hH hS hM projective_scalar_extension hX 𝒟 i hK y hy h_loc_3987
  have analytic_continuity_21 := integral_coordinate_bound_of_finrank_le hH hS hM projective_scalar_extension hX 𝒟 i hK z hz h_mem_2001
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := fraction_representation_mul hH hX hY (fraction_representation_mul hH hX (fraction_field_image_neg hH hX (fraction_field_image_pow hH hX h_loc_5685 2)) analytic_continuity_21)
  have t2 := fraction_representation_mul hH hX h_loc_5685 h_loc_1524
  refine fraction_field_image_mono_2 hH hX (exists_fraction_add hH hX t1 t2) ?_
  have : integral_coordinate_bound_1 b b s ≤ integral_coordinate_bound_1 b b b := by unfold integral_coordinate_bound_1; gcongr
  rw [integral_coordinate_budget]
  omega

end Deriv

section analytic_image_condition_3
variable {s : ℕ}

def integral_degree_bound_4 (b : ℕ) : ℕ := b.factorial * (b * integral_coordinate_budget b + 1)

theorem integral_specialization_bound (hH : arithmetic_point_stability) (hS : intermediate_field_integrality_2) (hM : integral_extension_condition_61) (projective_scalar_extension : intermediate_integrality_condition)
    {X b : ℕ} (hX : 2 ≤ X) {K : extension_index s} [FiniteDimensional (extension_index_2 s) K] (𝒟 : CoordinateDerivations K)
    (hs : s ≤ b) (hK : Module.finrank (extension_index_2 s) K ≤ b) (v : Fin s → K) (wed_100 : ∀ a, IsFractionFieldImage X b (v a)) :
    IsFractionFieldImage X (integral_degree_bound_4 b) (𝒟.det v) := by
  classical
  rw [CoordinateDerivations.det, Matrix.det_apply]
  have h_loc_5629 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      IsFractionFieldImage X (b * integral_coordinate_budget b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine fraction_field_image_unit_smul hH hX ?_ _
    have := fraction_field_image_prod hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := integral_coordinate_budget b) (fun i _ => by simpa using coordinate_derivation_bound_1 hH hS hM projective_scalar_extension hX 𝒟 i hs hK (wed_100 (σ i)))
    refine fraction_field_image_mono_2 hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := fraction_field_image_sum hH hX _ _ h_loc_5629
  refine fraction_field_image_mono_2 hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, integral_degree_bound_4]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def integral_height_bound_3 (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem fraction_field_image_aeval (hH : arithmetic_point_stability) {X b : ℕ} (hX : 2 ≤ X) {K : extension_index s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (wed_100 : ∀ i, IsFractionFieldImage X b (v i))
    (hP : projective_point_field_condition X b P) : IsFractionFieldImage X (integral_height_bound_3 b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have exists_weighted_homogeneous_monic_relation : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (exists_weighted_homogeneous_monic_relation d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have h_loc_5629 : ∀ d ∈ P.support,
      IsFractionFieldImage X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : IsFractionFieldImage X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine fraction_field_image_int_cast hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : IsFractionFieldImage X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := fraction_field_image_prod hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => fraction_field_image_mono_2 hH hX (fraction_field_image_pow hH hX (wed_100 i) (d i)) (Nat.mul_le_mul_right b (exists_weighted_homogeneous_monic_relation d hd i)))
      refine fraction_field_image_mono_2 hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact fraction_representation_mul hH hX hc hm
  have := fraction_field_image_sum hH hX _ _ h_loc_5629
  refine fraction_field_image_mono_2 hH hX this ?_
  rw [integral_height_bound_3]
  exact Nat.mul_le_mul hcard le_rfl

def integral_degree_bound (b : ℕ) : ℕ := integral_coordinate_budget b + integral_degree_bound_4 b + integral_height_bound_3 b

end analytic_image_condition_3

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.IntegralSubfields

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem intermediate_field_condition_104 : number_field_embedding_condition_10 := by
  intro hS hH hM projective_scalar_extension
  refine ⟨IntegralSubfields.integral_degree_bound, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ IntegralSubfields.integral_degree_bound b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨IntegralSubfields.fraction_field_image_inv hX hf, fun i => ?_⟩, fun v wed_100 => ?_, fun ι _ v P hι wed_100 hP => ?_⟩
  · exact IntegralSubfields.fraction_field_image_mono_2 hH hX (IntegralSubfields.coordinate_derivation_bound_1 hH hS hM projective_scalar_extension hX 𝒟 i hs hK hf)
      (hle (by unfold IntegralSubfields.integral_degree_bound; omega))
  · exact IntegralSubfields.fraction_field_image_mono_2 hH hX (IntegralSubfields.integral_specialization_bound hH hS hM projective_scalar_extension hX 𝒟 hs hK v wed_100)
      (hle (by unfold IntegralSubfields.integral_degree_bound; omega))
  · exact IntegralSubfields.fraction_field_image_mono_2 hH hX (IntegralSubfields.fraction_field_image_aeval hH hX v P hι wed_100 hP)
      (hle (by unfold IntegralSubfields.integral_degree_bound; omega))

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
