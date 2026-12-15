import P.RealPairingSmulLeft_M65588
import P.IntegralSymplecticAffineMap_M38883
import P.PrescribedLocalFactors_M87789

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def coordinate_matrix_transform_1 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem update_eq_add_single_1 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem real_pairing_rotate_coordinate (i : ν) (a b : period_coordinate_space ν) :
    real_pairing (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = real_pairing a b := by
  simp only [real_pairing, update_eq_add_single_1, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def symplectic_coordinate_map (i : ν) : IntegralSymplecticAffineMap ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  mat_110 := 0
  map_lattice l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, period_lattice_vector]⟩
  symm_preserves_lattice l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, period_lattice_vector]⟩
  sym_map := real_pairing_rotate_coordinate i

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_imaginary_part_positive (h : is_period_matrix W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_ne_zero_of_valued_family (h : is_period_matrix W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using diagonal_imaginary_part_positive h i

theorem det_coordinate_transform (i : ν) (W : Matrix ν ν ℂ) : (coordinate_matrix_transform_1 i W).det = 1 / W i i := by
  rw [coordinate_matrix_transform_1, ← cramer_apply, cramer_one]
  simp

theorem coordinate_transform_mul_vec_apply (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (coordinate_matrix_transform_1 i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (coordinate_matrix_transform_1 i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, update_eq_add_single_1, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem matrix_coordinate_update (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    period_matrix_first_pivot_transform i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [update_eq_add_single_1 x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (period_matrix_first_pivot_transform j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [period_matrix_first_pivot_transform, hk]; ring
    rw [Pi.add_apply, this]
    simp [period_matrix_first_pivot_transform]; ring
  · have : (period_matrix_first_pivot_transform i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [period_matrix_first_pivot_transform, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [period_matrix_first_pivot_transform, hj]; ring

theorem period_vector_transform (h : is_period_matrix W) (i : ν) (a : period_coordinate_space ν) :
    period_vector (period_matrix_first_pivot_transform i W) ((symplectic_coordinate_map i).map a) = coordinate_matrix_transform_1 i W *ᵥ period_vector W
      a := by
  have hτ := diagonal_ne_zero_of_valued_family h i
  have hx : Function.update (complexify_vector_1 a.1) i 0 i = 0 := Function.update_self ..
  have e1 : complexify_vector_1 ((symplectic_coordinate_map i).map a).1 = Function.update
    (Function.update (complexify_vector_1 a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexify_vector_1, symplectic_coordinate_map]
  have e2 : complexify_vector_1 ((symplectic_coordinate_map i).map a).2 = Function.update (complexify_vector_1 a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexify_vector_1, symplectic_coordinate_map]
  have spe_100 (j : ν) :
    (W *ᵥ Function.update (complexify_vector_1 a.1) i 0) j = (W *ᵥ complexify_vector_1 a.1) j - W j i * a.1
    i := by
    rw [update_eq_add_single_1, mulVec_add]
    simp [complexify_vector_1]; ring
  funext j
  rw [coordinate_transform_mul_vec_apply, period_vector, e1, e2, matrix_coordinate_update W hx]
  by_cases hj : j = i
  · subst hj
    simp only [period_vector, Pi.add_apply, Function.update_self, spe_100, ite_true, complexify_vector_1]
    field_simp; ring
  · simp only [period_vector, Pi.add_apply, Function.update_of_ne hj, spe_100, hj, ite_false,
      complexify_vector_1]
    field_simp; ring

omit [Fintype ν] in
private theorem period_transform_symmetric (h : W.IsSymm) (i : ν) : (period_matrix_first_pivot_transform i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [period_matrix_first_pivot_transform, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem quadratic_form_update_coordinate (h : is_period_matrix W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ period_matrix_first_pivot_transform i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrix_coordinate_update W hx, update_eq_add_single_1 x, add_dotProduct, single_dotProduct,
    Function.update_self,
    update_eq_add_single_1, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem siegel_period_transform (h : is_period_matrix W) (i : ν) :
    is_period_matrix (period_matrix_first_pivot_transform i W) := by
  have hs := period_transform_symmetric h.1 i
  have hτ := diagonal_ne_zero_of_valued_family h i
  have hp := diagonal_imaginary_part_positive h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (complexify_vector_1 y ⬝ᵥ Ω *ᵥ complexify_vector_1 y).im := by
    rw [complexify_dot_im, im_mul_vec_complexify, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : complexify_vector_1 x' i = 0 := by simp [complexify_vector_1, hx']
  have e1 : complexify_vector_1 x = Function.update (complexify_vector_1 x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexify_vector_1, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ complexify_vector_1 x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ complexify_vector_1 x') i) / W i i, by field_simp; ring⟩
  have e2 : complexify_vector_1 (x' + Pi.single i s.re) = complexify_vector_1 x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complexify_vector_1]
  have spe_100 : complexify_vector_1 x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ complexify_vector_1 x') i := by
    rw [dot_mul_vec_comm_of_symm h.1, single_dotProduct]
  have finite_prime_condition_of_max_valuation_diff : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (period_matrix_first_pivot_transform i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, quadratic_form_update_coordinate h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, spe_100,
      single_dotProduct, Pi.add_apply, finite_prime_condition_of_max_valuation_diff, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have twisted_real_part_cosine_bound : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [twisted_real_part_cosine_bound] using hy
    have has_fderiv_at_im_of_has_deriv_at : s.im ≠ 0 := fun has_fderiv_at_im_of_has_deriv_at => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
      by_cases hj : j = i
      · have : complexify_vector_1 (0          : ν → ℝ) = 0 := by funext k; simp [complexify_vector_1]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem period_transform_sign_conjugation {i : ν} (hτ : W i i ≠ 0) :
    period_matrix_first_pivot_transform i (period_matrix_first_pivot_transform i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [period_matrix_first_pivot_transform, hj, hk] <;> field_simp
  ring

theorem period_matrix_transform_surjective (h : is_period_matrix W) (i : ν) :
    ∃ Z, is_period_matrix Z ∧ period_matrix_first_pivot_transform i Z = W := by
  have h2 := siegel_period_transform (siegel_period_transform h i) i
  refine ⟨_, siegel_period_transform h2 i, ?_⟩
  rw [period_transform_sign_conjugation (diagonal_ne_zero_of_valued_family h2 i), period_transform_sign_conjugation (diagonal_ne_zero_of_valued_family h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def split_integer_coordinate_equiv (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem quadratic_form_add_single (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    dot_mul_vec_comm_of_symm h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem dot_coordinate_transform (h : is_period_matrix W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  have e : coordinate_matrix_transform_1 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [coordinate_transform_mul_vec_apply]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dot_mul_vec_comm_of_symm h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_coordinate_factor_1 (h : is_period_matrix W) (i : ν) (z : ν → ℂ) : riemann_theta W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    complex_phase ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := pos_def_lower_bound h.2
  have hs : Summable fun l : ν → ℤ =>
    complex_phase ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_exp_neg_sum_abs_1.mul_left _) fun l =>
      norm_theta_term_le_prod (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [riemann_theta, ← (split_integer_coordinate_equiv i).tsum_eq]
  refine ((split_integer_coordinate_equiv i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((split_integer_coordinate_equiv i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [split_integer_coordinate_equiv, m.2]
    · simp [split_integer_coordinate_equiv, hj]
  simp only [Function.comp_apply, e]
  rw [quadratic_form_add_single h.1, complex_phase_add, jacobiTheta₂_term]
  simp only [complex_phase]
  congr 2
  ring

private theorem period_matrix_coordinate_transform (h : is_period_matrix W) (i : ν) (z : ν → ℂ) :
    riemann_theta W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * complex_phase (-(z i ^ 2 / W i i)) * riemann_theta
      (period_matrix_first_pivot_transform i W) (coordinate_matrix_transform_1 i W *ᵥ z) := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  rw [theta_coordinate_factor_1 h i, theta_coordinate_factor_1 (siegel_period_transform h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : period_matrix_first_pivot_transform i W *ᵥ x = coordinate_matrix_transform_1 i W *ᵥ W *ᵥ x := by
    have e := matrix_coordinate_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, coordinate_transform_mul_vec_apply]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : period_matrix_first_pivot_transform i W i i = -1 / W i i := by simp [period_matrix_first_pivot_transform]
  have spe_100 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = complex_phase
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [complex_phase]
    congr 1
    ring
  have finite_prime_condition_of_max_valuation_diff : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [dot_coordinate_transform h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, spe_100, ← mulVec_smul, ← mulVec_add, coordinate_transform_mul_vec_apply,
    coordinate_transform_mul_vec_apply,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have integral_polynomial_hypothesis_of_aux_conditions := congrArg complex_phase finite_prime_condition_of_max_valuation_diff
  rw [complex_phase_add, complex_phase_add] at integral_polynomial_hypothesis_of_aux_conditions
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * integral_polynomial_hypothesis_of_aux_conditions

theorem symplectic_period_transform_1 (h : is_period_matrix W) (i : ν) :
    (symplectic_coordinate_map i).symplectic_period_relation W (period_matrix_first_pivot_transform i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diagonal_ne_zero_of_valued_family h i
  refine ⟨one_div_ne_zero ?_, ⟨coordinate_matrix_transform_1 i W, ?_, period_vector_transform h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_coordinate_transform, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : torsion_card_le_degree_pow 2 (symplectic_coordinate_map i).mat_110 = 0 := by
      rw [show (symplectic_coordinate_map i).mat_110 = 0 from rfl]
      ext j <;> simp [torsion_card_le_degree_pow, period_lattice_vector]
    have e1 : complexify_vector_1 ((symplectic_coordinate_map i).map a).1 = complexify_vector_1 a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((symplectic_coordinate_map i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [complexify_vector_1]
      · simp [complexify_vector_1, hj]
    have e2 : complexify_vector_1 a.1 ⬝ᵥ period_vector W a + -(period_vector W a i ^ 2 / W i i) =
        complexify_vector_1 ((symplectic_coordinate_map i).map a).1 ⬝ᵥ coordinate_matrix_transform_1 i W *ᵥ period_vector W a := by
      have spe_100 : period_vector W a i = (W *ᵥ complexify_vector_1 a.1) i + a.2 i := rfl
      rw [dot_coordinate_transform h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, spe_100, complexify_vector_1,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, stable_of_integral_pairing, add_zero, theta_value_1, theta_value_1, period_vector_transform h,
      period_matrix_coordinate_transform h i, ← e2, complex_phase_add]
    simp only [real_pairing, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, complex_phase_zero]
    ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.exists_root_reflection_matrix (n : ℕ) (a : period_coordinate_space ν) : congruent_mod_valuation n a a :=
  ⟨0, by rw [torsion_card_le_degree_pow, period_lattice_vector_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.trans {n : ℕ} {a b c : period_coordinate_space ν} (h : congruent_mod_valuation n a b)
    (h' : congruent_mod_valuation n b c) :
    congruent_mod_valuation n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', torsion_card_le_degree_pow, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_add,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_valuation.congruent_of_even_modulus {n : ℕ} {a b : period_coordinate_space ν} (hn : Even n) (h0 : n ≠ 0)
    (h : congruent_mod_valuation 2 a b) :
    congruent_mod_valuation n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have com_109 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion_card_le_degree_pow, torsion_card_le_degree_pow, period_lattice_vector_zsmul, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem PhasedCongruenceEquiv.exists_torsion_index_map (γ : PhasedCongruenceEquiv ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (torsion_card_le_degree_pow M l) = torsion_card_le_degree_pow M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.map_relation_iff M (torsion_card_le_degree_pow M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.congruent_of_even_modulus hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem PhasedCongruenceEquiv.gram_form_eq_divergence_pow : ∃ γ : PhasedCongruenceEquiv ν, ∀ Ω, γ.PrescribedLocalFactors Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, congruent_mod_valuation.exists_root_reflection_matrix _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem PhasedCongruenceEquiv.exists_phase_composition (γ δ : PhasedCongruenceEquiv ν) :
    ∃ ε : PhasedCongruenceEquiv ν, ∀ Ω W Z, γ.PrescribedLocalFactors Ω W → δ.PrescribedLocalFactors W Z → ε.PrescribedLocalFactors Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.map_relation_iff n _ _).trans (γ.map_relation_iff n a a'),
    ((δ.map_relation_iff 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.norm_phase_eq_one_1, δ.norm_phase_eq_one_1, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.exists_torsion_index_map hM h0 l
      rw [mul_pow, hl, γ.phase_pow_eq_one M l hM, δ.phase_pow_eq_one M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end NumberFieldEmbeddings_1

end
