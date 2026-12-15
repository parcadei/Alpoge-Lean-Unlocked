module
public import P.RationalWeierstrassCurve_M36133

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 WeierstrassCurve Matrix

namespace WeierstrassPrimeReduction

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev rational_curve_base_change (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  rational_weierstrass_curve.baseChange K

@[simp] lemma base_change_first_coefficient_zero : (rational_curve_base_change K).a₁ = 0 := by
  simp [rational_curve_base_change, rational_weierstrass_curve, WeierstrassCurve.baseChange]

@[simp] lemma rational_curve_a_two : (rational_curve_base_change K).a₂ = 0 := by
  simp [rational_curve_base_change, rational_weierstrass_curve, WeierstrassCurve.baseChange]

@[simp] lemma base_change_third_coefficient_zero : (rational_curve_base_change K).a₃ = 0 := by
  simp [rational_curve_base_change, rational_weierstrass_curve, WeierstrassCurve.baseChange]

@[simp] lemma base_change_a_four : (rational_curve_base_change K).a₄ = -1 := by
  simp [rational_curve_base_change, rational_weierstrass_curve, WeierstrassCurve.baseChange]

@[simp] lemma rational_curve_a_six_eq_zero : (rational_curve_base_change K).a₆ = 0 := by
  simp [rational_curve_base_change, rational_weierstrass_curve, WeierstrassCurve.baseChange]

lemma mul_by_i_nonsingular {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (rational_curve_base_change K).toAffine.Nonsingular x y) :
    (rational_curve_base_change K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [base_change_first_coefficient_zero, rational_curve_a_two, base_change_third_coefficient_zero, base_change_a_four,
    rational_curve_a_six_eq_zero] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def mul_by_i {i : K} (hi : i ^ 2 = -1) :
    (rational_curve_base_change K).toAffine.Point → (rational_curve_base_change K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (mul_by_i_nonsingular hi h)

lemma mul_by_i_slope {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (rational_curve_base_change K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (rational_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have mul_vec_mem_kernel : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, base_change_first_coefficient_zero, rational_curve_a_two, base_change_third_coefficient_zero,
    base_change_a_four, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, mul_vec_mem_kernel] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma mul_by_i_add {i : K} (hi : i ^ 2 = -1) (P Q : (rational_curve_base_change K).toAffine.Point) :
    mul_by_i hi (P + Q) = mul_by_i hi P + mul_by_i hi Q := by
  have mul_vec_mem_kernel : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (rational_curve_base_change K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (rational_curve_base_change K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, base_change_first_coefficient_zero, base_change_third_coefficient_zero] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (rational_curve_base_change K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, base_change_first_coefficient_zero, base_change_third_coefficient_zero] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ mul_vec_mem_kernel (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, mul_by_i_slope hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, base_change_first_coefficient_zero,
      rational_curve_a_two, base_change_third_coefficient_zero]
    constructor
    · linear_combination (-(rational_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (rational_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def complex_multiplication_by_i {i : K} (hi : i ^ 2 = -1) :
    (rational_curve_base_change K).toAffine.Point →+ (rational_curve_base_change K).toAffine.Point :=
  AddMonoidHom.mk' (mul_by_i hi) (mul_by_i_add hi)

lemma mul_by_i_twice {i : K} (hi : i ^ 2 = -1) (P : (rational_curve_base_change K).toAffine.Point) :
    mul_by_i hi (mul_by_i hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, base_change_first_coefficient_zero, base_change_third_coefficient_zero]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma mul_by_neg_i {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (rational_curve_base_change K).toAffine.Point) : mul_by_i hi' P = -mul_by_i hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, base_change_first_coefficient_zero, base_change_third_coefficient_zero]
    exact ⟨trivial, by ring⟩

lemma mul_by_i_congr {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (rational_curve_base_change K).toAffine.Point) : mul_by_i hi P = mul_by_i hj P := by
  subst hij
  rfl

lemma map_sq_eq_neg_one {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma galois_action_mul_by_i (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : weierstrass_representation_space rational_weierstrass_curve) :
    galois_action_on_points rational_weierstrass_curve σ (mul_by_i hi P) =
      mul_by_i (map_sq_eq_neg_one σ hi) (galois_action_on_points rational_weierstrass_curve σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma galois_mul_by_i_up_to_sign (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : weierstrass_representation_space rational_weierstrass_curve,
      galois_action_on_points rational_weierstrass_curve σ (mul_by_i hi P) =
        (s : ℤ) • mul_by_i hi (galois_action_on_points rational_weierstrass_curve σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination map_sq_eq_neg_one σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [galois_action_mul_by_i, mul_by_i_congr _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [galois_action_mul_by_i, mul_by_i_congr _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      mul_by_neg_i hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma map_zmod_smul_eq_val_smul_1 {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma exists_ltwo_coordinate {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space rational_weierstrass_curve}
    (he : torsion_basis_condition_1 rational_weierstrass_curve p e)
    (f : weierstrass_representation_space rational_weierstrass_curve →+ weierstrass_representation_space rational_weierstrass_curve) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def weierstrass_endomorphism_matrix {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space rational_weierstrass_curve}
    (he : torsion_basis_condition_1 rational_weierstrass_curve p e)
    (f : weierstrass_representation_space rational_weierstrass_curve →+ weierstrass_representation_space rational_weierstrass_curve) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (exists_ltwo_coordinate he f (Pi.single k 1)).choose

lemma representation_matrix_apply {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space rational_weierstrass_curve}
    (he : torsion_basis_condition_1 rational_weierstrass_curve p e)
    (f : weierstrass_representation_space rational_weierstrass_curve →+ weierstrass_representation_space rational_weierstrass_curve) (a : Fin 2 → ZMod p) :
    e (a ᵥ* weierstrass_endomorphism_matrix he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have blo_104 : a ᵥ* weierstrass_endomorphism_matrix he f = a 0 • weierstrass_endomorphism_matrix he f 0 + a 1 • weierstrass_endomorphism_matrix he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have height_bihomogeneous_le : ∀ k, e (weierstrass_endomorphism_matrix he f k) = f (e (Pi.single k 1)) :=
    fun k => (exists_ltwo_coordinate he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], blo_104,
    map_add, map_zmod_smul_eq_val_smul_1, map_zmod_smul_eq_val_smul_1, height_bihomogeneous_le, height_bihomogeneous_le, map_add, map_zmod_smul_eq_val_smul_1, map_zmod_smul_eq_val_smul_1,
    map_add, map_nsmul, map_nsmul]

lemma mul_by_i_matrix_square {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space rational_weierstrass_curve}
    (he : torsion_basis_condition_1 rational_weierstrass_curve p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    weierstrass_endomorphism_matrix he (complex_multiplication_by_i hi) * weierstrass_endomorphism_matrix he (complex_multiplication_by_i hi) = -1 := by
  have key : ∀ a, a ᵥ* (weierstrass_endomorphism_matrix he (complex_multiplication_by_i hi) * weierstrass_endomorphism_matrix he (complex_multiplication_by_i hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, representation_matrix_apply, representation_matrix_apply, map_neg]
    exact mul_by_i_twice hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma nonsplit_of_square_neg_one {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : J * J = -1)
    (hp : p % 4 = 3) : zmod_two_by_two_matrix_condition J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have h_loc_19828 := congrFun (congrFun blo_104 0) 0
  have hei_103 := congrFun (congrFun blo_104 0) 1
  have hlo_156 := congrFun (congrFun blo_104 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h_loc_19828 hei_103 hlo_156
  have trace_bound_of_entry_bounds : J 0 0 + J 1 1 = 0 := by
    by_contra eva_108
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hei_103 : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right eva_108
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination hlo_156 : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right eva_108
    exact hsq (J 0 0) (by rw [hb] at h_loc_19828; linear_combination h_loc_19828)
  refine ⟨by rw [trace_fin_two]; exact trace_bound_of_entry_bounds, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + h_loc_19828 - J 0 0 * trace_bound_of_entry_bounds

lemma rational_curve_prime_reduction (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space rational_weierstrass_curve} (he : torsion_basis_condition_1 rational_weierstrass_curve p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : weierstrass_reduction_condition_at_nat rational_weierstrass_curve p := by
  refine ⟨e, weierstrass_endomorphism_matrix he (complex_multiplication_by_i hi), he,
    nonsplit_of_square_neg_one (mul_by_i_matrix_square he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := galois_mul_by_i_up_to_sign σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [representation_matrix_apply, representation_matrix_apply]
  change galois_action_on_points _ σ (mul_by_i hi (e a)) = _ • mul_by_i hi (e b)
  rw [hs, hab]

end WeierstrassPrimeReduction

theorem weierstrass_prime_criterion_6 : prime_torsion_hypothesis := by
  intro hT p hp h_le_3848
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : rational_weierstrass_curve.Δ ≠ 0 := by
    norm_num [rational_weierstrass_curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ rational_weierstrass_curve p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact WeierstrassPrimeReduction.rational_curve_prime_reduction h_le_3848 he hi

end w_arith.Variants_1.is_surjective_mod_prime
