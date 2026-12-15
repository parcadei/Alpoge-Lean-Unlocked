import P.ExistsSymplecticActionWithShift_M15912

set_option autoImplicit false

noncomputable section

namespace is_admissible_matrix.is_double_indexing.RealLimits

open Filter Topology

variable {A : Type} [AddCommGroup A] [Module ℚ A]

def ProductCoordinateModel (f : A → ℝ) (x y : A) : ℝ := (f (x + y) - f (x - y)) / 4

theorem zero_and_even_of_parallelogram (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 ∧ ∀ y, f (-y) = f y := by
  have h0 : f 0 = 0 := by
    have := hf 0 0
    rw [add_zero, sub_zero] at this
    linarith
  refine ⟨h0, fun y => ?_⟩
  have := hf 0 y
  rw [zero_add, zero_sub] at this
  linarith

theorem polarization_add_left_2 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (u v y : A) :
    ProductCoordinateModel f (u + v) y = ProductCoordinateModel f u y + ProductCoordinateModel f v y := by
  obtain ⟨h0, hneg⟩ := zero_and_even_of_parallelogram f hf
  obtain ⟨x, x', hu, wed_100⟩ : ∃ x x' : A, x + x' = u ∧ x - x' = v :=
    ⟨(1 / 2 : ℚ) • (u + v), (1 / 2 : ℚ) • (u - v), by module, by module⟩
  subst hu wed_100
  have e0 : x + x' + (x - x') = x + x := by abel
  rw [e0]
  have shifted_commutator_sandwich_eq_zero : f (x + x' + y) + f (x - x' + y) = 2 * f (x + y) + 2 * f x' := by
    have := hf (x + y) x'
    rwa [show x + y + x' = x + x' + y by abel, show x + y - x' = x - x' + y by abel] at this
  have mul_106 : f (x + x' - y) + f (x - x' - y) = 2 * f (x - y) + 2 * f x' := by
    have := hf (x - y) x'
    rwa [show x - y + x' = x + x' - y by abel, show x - y - x' = x - x' - y by abel] at this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : f (x + x + y) + f y = 2 * f (x + y) + 2 * f x := by
    have := hf (x + y) x
    rwa [show x + y + x = x + x + y by abel, show x + y - x = y by abel] at this
  have scaled_product_le_scaled_sq : f (x + x - y) + f (-y) = 2 * f (x - y) + 2 * f x := by
    have := hf (x - y) x
    rwa [show x - y + x = x + x - y by abel, show x - y - x = -y by abel] at this
  rw [hneg] at scaled_product_le_scaled_sq
  unfold ProductCoordinateModel
  linarith

theorem polarization_apply_self (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : A) :
    ProductCoordinateModel f x x = f x := by
  obtain ⟨h0, -⟩ := zero_and_even_of_parallelogram f hf
  have := hf x x
  rw [sub_self, h0] at this
  unfold ProductCoordinateModel
  rw [sub_self, h0]
  linarith

theorem polarization_symm (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    ProductCoordinateModel f x y = ProductCoordinateModel f y x := by
  obtain ⟨-, hneg⟩ := zero_and_even_of_parallelogram f hf
  unfold ProductCoordinateModel
  rw [add_comm y x, show y - x = -(x - y) by abel, hneg]

def polarization_add_hom_1 (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun u => ProductCoordinateModel f u y) (fun u v => polarization_add_left_2 f hf u v y)

def polar_bilinear_form (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) : A →ₗ[ℚ] A →ₗ[ℚ] ℝ :=
  LinearMap.mk₂ ℚ (ProductCoordinateModel f) (fun u v y => polarization_add_left_2 f hf u v y)
    (fun c u y => map_rat_smul (polarization_add_hom_1 f hf y) c u)
    (fun u y z => by rw [polarization_symm f hf, polarization_add_left_2 f hf, polarization_symm f hf y, polarization_symm f hf z])
    (fun c u y => by
      rw [polarization_symm f hf, polarization_symm f hf u]
      exact map_rat_smul (polarization_add_hom_1 f hf u) c y)

theorem polar_form_apply (f : A → ℝ) (hf : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x y : A) :
    polar_bilinear_form f hf x y = ProductCoordinateModel f x y := rfl

end is_admissible_matrix.is_double_indexing.RealLimits

namespace is_admissible_matrix.is_double_indexing

open Filter Topology is_admissible_matrix.is_double_indexing.RealLimits

theorem complex_binary_matrix_condition : is_admissible_matrix.galois_equivariant_correspondence_growth.complex_binary_matrix := by
  intro A _ _ h C hpos hC
  have analytic_geometry : 2 * h 0 ≤ C := by
    have h_loc_19828 := hC 0 0
    rw [add_zero, sub_zero] at h_loc_19828
    have := (abs_le.mp h_loc_19828).1
    linarith
  have h_le_6949 : 0 ≤ C := by linarith [hpos 0]
  have h_loc_1644 : ∀ x, |h (x + x) - 4 * h x| ≤ 3 * C / 2 := by
    intro x
    have h1 := hC x x
    rw [sub_self] at h1
    obtain ⟨a1, a2⟩ := abs_le.mp h1
    have := hpos 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℕ → A → ℝ := fun n x => h ((2 ^ n : ℕ) • x) / 4 ^ n
  have hX : ∀ (n : ℕ) (x : A), (2 ^ (n + 1) : ℕ) • x = (2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x := by
    intro n x
    rw [pow_succ, mul_two, add_nsmul]
  have exists_square_parameter_configuration : ∀ x n, dist (g n x) (g (n + 1) x) ≤ 3 * C / 8 * (1 / 4) ^ n := by
    intro x n
    have e : g n x - g (n + 1) x = -(h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • x) - 4 * h ((2 ^ n : ℕ) • x)) / 4 ^ (n + 1) := by
      simp only [g]
      rw [hX, pow_succ]
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1))]
    have := h_loc_1644 ((2 ^ n : ℕ) • x)
    rw [div_le_iff₀ (by positivity)]
    have e2 : 3 * C / 8 * (1 / 4 : ℝ) ^ n * 4 ^ (n + 1) = 3 * C / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
      ring
    rw [e2]
    exact this
  have hcs : ∀ x, CauchySeq (fun n => g n x) := fun x =>
    cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (exists_square_parameter_configuration x)
  let f : A → ℝ := fun x => limUnder atTop (fun n => g n x)
  have ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := fun x => (hcs x).tendsto_limUnder
  have hnn : ∀ x, 0 ≤ f x := fun x =>
    ge_of_tendsto' (ht x) (fun n => div_nonneg (hpos _) (by positivity))
  have h_loc_8553 : ∀ x, |f x - h x| ≤ C := by
    intro x
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (exists_square_parameter_configuration x) (ht x)
    have symmetric_shear_conjugation : g 0 x = h x := by simp [g]
    rw [symmetric_shear_conjugation, Real.dist_eq, abs_sub_comm] at this
    have spe_100 : 3 * C / 8 / (1 - 1 / 4 : ℝ) = C / 2 := by ring
    rw [spe_100] at this
    linarith
  have to_homogeneous_elimination_data : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
    intro x y
    have tendsto_coeff_sum_smul : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop
        (𝓝 (f (x + y) + f (x - y) - 2 * f x - 2 * f y)) :=
      ((((ht _).add (ht _)).sub ((ht x).const_mul 2)).sub ((ht y).const_mul 2))
    have t0 : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
      rwa [mul_zero] at this
    have tendsto_padic_of_pow_dvd_sub : Tendsto (fun n => g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) t0
      have e : g n (x + y) + g n (x - y) - 2 * g n x - 2 * g n y =
          (h ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) + h ((2 ^ n : ℕ) • x - (2 ^ n : ℕ) • y)
            - 2 * h ((2 ^ n : ℕ) • x) - 2 * h ((2 ^ n : ℕ) • y)) / 4 ^ n := by
        simp only [g]
        rw [smul_add, smul_sub]
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n),
        div_le_iff₀ (by positivity)]
      have e2 : C * (1 / 4 : ℝ) ^ n * 4 ^ n = C := by
        rw [one_div, inv_pow]
        field_simp
      rw [e2]
      exact hC _ _
    have := tendsto_nhds_unique tendsto_coeff_sum_smul tendsto_padic_of_pow_dvd_sub
    linarith
  refine ⟨polar_bilinear_form f to_homogeneous_elimination_data, fun x y => ?_, fun x => ?_⟩
  · rw [polar_form_apply, polar_form_apply, polarization_symm f to_homogeneous_elimination_data]
  · rw [polar_form_apply, polarization_apply_self f to_homogeneous_elimination_data]
    exact ⟨hnn x, h_loc_8553 x⟩

end is_admissible_matrix.is_double_indexing

end
