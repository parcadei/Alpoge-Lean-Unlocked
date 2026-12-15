import P.IntegralSymplecticAffineMap_M10557
import P.ExAdd_M92845

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def coordinate_matrix_transform_1 (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem update_eq_add_single_1 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem symplectic_pairing_rotate_coord (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, update_eq_add_single_1, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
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
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, exists_kernel_vector_or_bounded_multiplier]⟩
  symm_preserves_lattice l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, exists_kernel_vector_or_bounded_multiplier]⟩
  sym_map := symplectic_pairing_rotate_coord i

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_imaginary_part_positive (h : Adj_101 W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_ne_zero_of_valued_family (h : Adj_101 W) (i : ν) : W i i ≠ 0 := fun h0 => by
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
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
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

theorem coordinate_transform_mul_vec (h : Adj_101 W) (i : ν) (a : V ν) :
    eve_101 (period_matrix_first_pivot_transform i W) ((symplectic_coordinate_map i).map a) = coordinate_matrix_transform_1 i W *ᵥ eve_101 W a := by
  have hτ := diagonal_ne_zero_of_valued_family h i
  have hx : Function.update (complex_of_rooted_direction_system a.1) i 0 i = 0 := Function.update_self ..
  have e1 : complex_of_rooted_direction_system ((symplectic_coordinate_map i).map a).1 = Function.update (Function.update (complex_of_rooted_direction_system a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, complex_of_rooted_direction_system, symplectic_coordinate_map]
  have e2 : complex_of_rooted_direction_system ((symplectic_coordinate_map i).map a).2 = Function.update (complex_of_rooted_direction_system a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complex_of_rooted_direction_system, symplectic_coordinate_map]
  have spe_100 (j : ν) : (W *ᵥ Function.update (complex_of_rooted_direction_system a.1) i 0) j = (W *ᵥ complex_of_rooted_direction_system a.1) j - W j i * a.1 i := by
    rw [update_eq_add_single_1, mulVec_add]
    simp [complex_of_rooted_direction_system]; ring
  funext j
  rw [coordinate_transform_mul_vec_apply, eve_101, e1, e2, matrix_coordinate_update W hx]
  by_cases hj : j = i
  · subst hj
    simp only [eve_101, Pi.add_apply, Function.update_self, spe_100, ite_true, complex_of_rooted_direction_system]
    field_simp; ring
  · simp only [eve_101, Pi.add_apply, Function.update_of_ne hj, spe_100, hj, ite_false, complex_of_rooted_direction_system]
    field_simp; ring

omit [Fintype ν] in
theorem period_transform_symmetric (h : W.IsSymm) (i : ν) : (period_matrix_first_pivot_transform i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [period_matrix_first_pivot_transform, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem quadratic_form_update_coordinate (h : Adj_101 W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ period_matrix_first_pivot_transform i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [matrix_coordinate_update W hx, update_eq_add_single_1 x, add_dotProduct, single_dotProduct, Function.update_self,
    update_eq_add_single_1, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem siegel_period_transform (h : Adj_101 W) (i : ν) : Adj_101 (period_matrix_first_pivot_transform i W) := by
  have hs := period_transform_symmetric h.1 i
  have hτ := diagonal_ne_zero_of_valued_family h i
  have hp := diagonal_imaginary_part_positive h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (complex_of_rooted_direction_system y ⬝ᵥ Ω *ᵥ complex_of_rooted_direction_system y).im := by
    rw [imaginary_part_real_dot_product, im_mul_vec_real_1, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : complex_of_rooted_direction_system x' i = 0 := by simp [complex_of_rooted_direction_system, hx']
  have e1 : complex_of_rooted_direction_system x = Function.update (complex_of_rooted_direction_system x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, complex_of_rooted_direction_system, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ complex_of_rooted_direction_system x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ complex_of_rooted_direction_system x') i) / W i i, by field_simp; ring⟩
  have e2 : complex_of_rooted_direction_system (x' + Pi.single i s.re) = complex_of_rooted_direction_system x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, complex_of_rooted_direction_system]
  have spe_100 : complex_of_rooted_direction_system x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ complex_of_rooted_direction_system x') i := by
    rw [dot_mulvec_comm_of_symmetric h.1, single_dotProduct]
  have finite_prime_condition_of_max_valuation_diff : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (period_matrix_first_pivot_transform i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, quadratic_form_update_coordinate h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, spe_100,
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
      · have : complex_of_rooted_direction_system (0 : ν → ℝ) = 0 := by funext k; simp [complex_of_rooted_direction_system]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem period_transform_sign_conjugation {i : ν} (hτ : W i i ≠ 0) : period_matrix_first_pivot_transform i (period_matrix_first_pivot_transform i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [period_matrix_first_pivot_transform, hj, hk] <;> field_simp
  ring

theorem period_matrix_transform_surjective (h : Adj_101 W) (i : ν) : ∃ Z, Adj_101 Z ∧ period_matrix_first_pivot_transform i Z = W := by
  have h2 := siegel_period_transform (siegel_period_transform h i) i
  refine ⟨_, siegel_period_transform h2 i, ?_⟩
  rw [period_transform_sign_conjugation (diagonal_ne_zero_of_valued_family h2 i), period_transform_sign_conjugation (diagonal_ne_zero_of_valued_family h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end NumberFieldEmbeddings_1
