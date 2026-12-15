import P.PolynomialAtlasHypotheses_M88753
import P.ExistsBoundedEliminantOfInvariantFamil_M35441

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g : ℕ}

def box_divisibility_of_separation (y : power_series_order_ideal g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def is_term_grouped_coefficients (y : power_series_order_ideal g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def exists_bounded_integer_scaling (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def shifted_cyclic_ratio (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : Fin g → ℂ := box_divisibility_of_separation y - τ *ᵥ is_term_grouped_coefficients y
def theta_series_term_1 (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((exists_bounded_integer_scaling n - is_term_grouped_coefficients x) ⬝ᵥ τ *ᵥ (exists_bounded_integer_scaling n - is_term_grouped_coefficients x) / 2 + (exists_bounded_integer_scaling n - is_term_grouped_coefficients x) ⬝ᵥ (box_divisibility_of_separation x + z) + is_term_grouped_coefficients x ⬝ᵥ box_divisibility_of_separation x / 2)
def filtered_prime_power_condition (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, theta_series_term_1 τ x z n

theorem determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem ex_pow_succ_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem quadratic_exp_invariant_int_shift (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem ex_zero_2 : ex 0 = 1 := by simp [ex]
theorem automorphy_bound_of_finite_cosets (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem norm_ex_1 (a : ℝ) : ‖ex a‖ = 1 := by simp [automorphy_bound_of_finite_cosets]

theorem box_map_add (x y : power_series_order_ideal g → ℝ) : box_divisibility_of_separation (x + y) = box_divisibility_of_separation x + box_divisibility_of_separation y := funext fun j => by simp [box_divisibility_of_separation]
theorem grouped_coefficients_add (x y : power_series_order_ideal g → ℝ) : is_term_grouped_coefficients (x + y) = is_term_grouped_coefficients x + is_term_grouped_coefficients y := funext fun j => by simp [is_term_grouped_coefficients]
theorem box_divisor_smul (t : ℝ) (y : power_series_order_ideal g → ℝ) : box_divisibility_of_separation (t • y) = (t : ℂ) • box_divisibility_of_separation y := funext fun j => by simp [box_divisibility_of_separation]
theorem complexify_real_smul (t : ℝ) (y : power_series_order_ideal g → ℝ) : is_term_grouped_coefficients (t • y) = (t : ℂ) • is_term_grouped_coefficients y := funext fun j => by simp [is_term_grouped_coefficients]
theorem shifted_cyclic_ratio_add (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : shifted_cyclic_ratio τ (x + y) = shifted_cyclic_ratio τ x + shifted_cyclic_ratio τ y := by
  rw [shifted_cyclic_ratio, shifted_cyclic_ratio, shifted_cyclic_ratio, box_map_add, grouped_coefficients_add, mulVec_add]; abel
theorem shifted_cyclic_ratio_real_smul (τ : WittCoordinateLift g) (t : ℝ) (y : power_series_order_ideal g → ℝ) : shifted_cyclic_ratio τ (t • y) = (t : ℂ) • shifted_cyclic_ratio τ y := by
  rw [shifted_cyclic_ratio, shifted_cyclic_ratio, box_divisor_smul, complexify_real_smul, mulVec_smul, smul_sub]

theorem characteristic_locus_eq_local_eval (x y : power_series_order_ideal g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(box_divisibility_of_separation x ⬝ᵥ is_term_grouped_coefficients y) + is_term_grouped_coefficients x ⬝ᵥ box_divisibility_of_separation y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, box_divisibility_of_separation, is_term_grouped_coefficients]

theorem complex_transform_eq_cast (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : complex_series_value τ y = filtered_prime_power_condition τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((exists_bounded_integer_scaling n + -is_term_grouped_coefficients y) ⬝ᵥ τ *ᵥ (exists_bounded_integer_scaling n + -is_term_grouped_coefficients y) / 2 + (exists_bounded_integer_scaling n + -is_term_grouped_coefficients y) ⬝ᵥ box_divisibility_of_separation y - (-is_term_grouped_coefficients y) ⬝ᵥ box_divisibility_of_separation y / 2) = _
  rw [theta_series_term_1, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem complex_transform_cast (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : complex_series_value τ y = number_field_prime_condition_16.period_point_functional τ fun i => (y i : ℂ) := by
  rw [complex_transform_eq_cast]
  refine tsum_congr fun n => ?_
  rw [theta_series_term_1, add_zero]; rfl

theorem symmetric_theta_factorization {τ : WittCoordinateLift g} (hτ : τ.IsSymm) (x y : power_series_order_ideal g → ℝ) :
    weight_lt_of_boundary_bound τ x y = ex (-(is_term_grouped_coefficients y ⬝ᵥ shifted_cyclic_ratio τ y) / 2) * filtered_prime_power_condition τ x (shifted_cyclic_ratio τ y) := by
  rw [weight_lt_of_boundary_bound, complex_transform_eq_cast, filtered_prime_power_condition, filtered_prime_power_condition, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [theta_series_term_1, theta_series_term_1, ← determinant_product_equations_add, ← determinant_product_equations_add, characteristic_locus_eq_local_eval, box_map_add, grouped_coefficients_add, shifted_cyclic_ratio, ← sub_sub]
  generalize exists_bounded_integer_scaling n - is_term_grouped_coefficients x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * number_field_prime_condition_16.symmetric_dot_mul_swap hτ u (is_term_grouped_coefficients y) + (1 / 2 : ℂ) * dotProduct_comm (box_divisibility_of_separation x) (is_term_grouped_coefficients y)

theorem norm_weight_eq_norm_sum (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : ‖weight_lt_of_boundary_bound τ x y‖ = ‖complex_series_value τ (x + y)‖ := by
  rw [weight_lt_of_boundary_bound, norm_mul, automorphy_bound_of_finite_cosets]; simp

theorem shifted_ratio_imaginary_part (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : (fun j => (shifted_cyclic_ratio τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [shifted_cyclic_ratio, box_divisibility_of_separation, is_term_grouped_coefficients, mulVec, dotProduct, im_sum]

theorem shifted_ratio_real_part (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) :
    (fun j => (shifted_cyclic_ratio τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [shifted_cyclic_ratio, box_divisibility_of_separation, is_term_grouped_coefficients, mulVec, dotProduct, re_sum]

theorem eq_zero_of_shifted_cyclic_ratio_eq_zero {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {y : power_series_order_ideal g → ℝ} (h : shifted_cyclic_ratio τ y = 0) : y = 0 := by
  have h1 := shifted_ratio_imaginary_part τ y
  have h2 := shifted_ratio_real_part τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem shifted_cyclic_ratio_injective {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {y y' : power_series_order_ideal g → ℝ} (h : shifted_cyclic_ratio τ y = shifted_cyclic_ratio τ y') : y = y' := by
  refine sub_eq_zero.1 (eq_zero_of_shifted_cyclic_ratio_eq_zero hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', shifted_cyclic_ratio_add, shifted_cyclic_ratio_real_smul, h]; simp

theorem shifted_cyclic_ratio_surjective {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (z : Fin g → ℂ) : ∃ y, shifted_cyclic_ratio τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (shifted_ratio_real_part τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (shifted_ratio_imaginary_part τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end is_admissible_matrix.B
