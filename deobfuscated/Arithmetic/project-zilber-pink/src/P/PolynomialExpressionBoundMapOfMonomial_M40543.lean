import P.HomogeneousIdealVanishesSmul_M77739
import P.DifferentialGeneratingSystem_M56149
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : upper_half_plane_relation G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (coordinate_linear_map_2 G × coordinate_linear_map_2 G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : upper_half_plane_relation G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem hom_zero_const (a : ℂ) : Hom 0 fun _ : upper_half_plane_relation G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem coordinate_entry_hom (i j : coordinate_linear_map_2 G) : Hom 1 fun c : upper_half_plane_relation G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : upper_half_plane_relation G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem block_mem_hom_iff [Fintype m] {e : ℕ} {F : m → upper_half_plane_relation G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def matrix_function_degree_condition (e : ℕ) (F : upper_half_plane_relation G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem constant_matrix_degree_zero (a : Matrix m n ℂ) : matrix_function_degree_condition 0 fun _ : upper_half_plane_relation G ℂ => a := fun _ _ => hom_zero_const _
theorem matrix_function_degree_condition.mul [Fintype n] {e e' : ℕ} {F : upper_half_plane_relation G ℂ → Matrix m n ℂ} {F' : upper_half_plane_relation G ℂ → Matrix n k ℂ} (h : matrix_function_degree_condition e F)
    (h' : matrix_function_degree_condition e' F') : matrix_function_degree_condition (e + e') fun c => F c * F' c := fun i j => block_mem_hom_iff fun l => (h i l).mul (h' l j)
theorem matrix_function_degree_condition.polynomial_expression_bound_map_of_monomials {e : ℕ} {F : upper_half_plane_relation G ℂ → upper_half_plane_relation g ℂ} (h : matrix_function_degree_condition e F) (p : upper_half_plane_relation g ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ) :
    matrix_function_degree_condition e fun c => p (F c) := fun i j => by
  have h1 := block_mem_hom_iff fun a : power_series_order_ideal g × power_series_order_ideal g => (h a.1 a.2).mul (hom_zero_const (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [linear_map_eq_sum_matrix_units p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (GermExpressionBound G)} {𝒵 : Set (upper_half_plane_relation G ℂ × ℂ)}
theorem homogeneous_normalization (C : subgroup_set_condition Γ 𝒵) (e : ℕ) {F : upper_half_plane_relation G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * integral_matrix_over_ring ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from homogeneous_ideal_vanishes_smul a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem normalized_value_eq_identity_value (C : subgroup_set_condition Γ 𝒵) (e : ℕ) {F : upper_half_plane_relation G ℂ → Matrix m n ℂ} (h : matrix_function_degree_condition (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * integral_matrix_over_ring ℂ γ) = F z.1) {z : upper_half_plane_relation G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (homogeneous_normalization C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem upper_left_block_apply {R : Type} (A : upper_half_plane_relation (g + r) R) (x y : power_series_order_ideal g) : algebraic_descent_of_valuation_tests A x y = A (spe_100 g r (.inl x)) (spe_100 g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem algebraic_descent_mul {c γ : upper_half_plane_relation (g + r) ℂ} (h : ∀ x j, c (spe_100 g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (spe_100 g r (.inr (.inr j))) (spe_100 g r (.inl y)) = 0) : algebraic_descent_of_valuation_tests (c * γ) = algebraic_descent_of_valuation_tests c * algebraic_descent_of_valuation_tests γ := by
  ext x y
  have h1 : ∀ j, c (spe_100 g r (.inl x)) (spe_100 g r (.inr (.inl j))) = 0 := h x
  rw [upper_left_block_apply, Matrix.mul_apply, Matrix.mul_apply, ← (spe_100 g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, upper_left_block_apply]
def upper_half_plane_transform_1 (x : upper_half_plane_relation g ℂ) : upper_half_plane_relation g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem transform_mul_rev (x y : upper_half_plane_relation g ℂ) : upper_half_plane_transform_1 (x * y) = upper_half_plane_transform_1 y * upper_half_plane_transform_1 x := by
  simp only [upper_half_plane_transform_1, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem transform_one : upper_half_plane_transform_1 (1 : upper_half_plane_relation g ℂ) = 1 := by
  rw [upper_half_plane_transform_1, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem analytic_polynomial_criterion_12 : continuous_lift_condition := by
  intro _ count_le_succ_height_mul_pi dot_product_singleton_words g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := exists_linear_projection count_le_succ_height_mul_pi hn
  have ne : ∀ (x : power_series_order_ideal g) (j : Fin r), spe_100 g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((spe_100 g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, integral_matrix_over_ring ℂ γ i (.inl (Fin.natAdd g j)) = (1 : upper_half_plane_relation (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [integral_matrix_over_ring, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, integral_matrix_over_ring ℂ γ (spe_100 g r (.inr (.inr j))) (spe_100 g r (.inl y)) = 0) ∧
      upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)) * algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (dot_product_singleton_words g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← complexification_integral_matrix, definable_formula_exists_arrays]
      simp [is_admissible_matrix.toC, rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]
    · rw [show algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ) = integral_matrix_over_ring ℂ γ₀ by rw [integral_matrix_over_ring, integral_matrix_over_ring, bracket_quadratic_form_le]; rfl, upper_half_plane_transform_1, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (integral_matrix_over_ring ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (integral_matrix_mem_symplectic_group ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => homogeneous_normalization C 1 ((coordinate_entry_hom i (.inl (Fin.natAdd g j))).mul (coordinate_entry_hom i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * integral_matrix_over_ring ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, algebraic_descent_of_valuation_tests (z.1 * integral_matrix_over_ring ℂ γ) = algebraic_descent_of_valuation_tests z.1 * algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ) := fun z hz γ hγ =>
    algebraic_descent_mul (fun x j => by
      have h1 := (sq j (spe_100 g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : matrix_function_degree_condition 1 fun c : upper_half_plane_relation (g + r) ℂ => algebraic_descent_of_valuation_tests c := fun i j => coordinate_entry_hom _ _
  have exists_normalized_moment_derivative : matrix_function_degree_condition 1 fun c : upper_half_plane_relation (g + r) ℂ => upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests c) :=
    ((constant_matrix_degree_zero _).mul (e' := 1) fun i j => hp1 j i).mul (constant_matrix_degree_zero _)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ y : upper_half_plane_relation g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1) * is_admissible_matrix.toC y * upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)) = is_admissible_matrix.toC y := fun y hy => by
    have h1 := normalized_value_eq_identity_value C 1 ((hp1.mul (constant_matrix_degree_zero (is_admissible_matrix.toC y))).mul exists_normalized_moment_derivative) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, transform_mul_rev, Matrix.mul_assoc (algebraic_descent_of_valuation_tests z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [descent_one_1, transform_one, Matrix.one_mul, Matrix.mul_one] at h1
  have scaled_product_le_scaled_sq : ∀ y : upper_half_plane_relation g ℂ, algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1) * p (upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)) * y * algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)) *
      upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := normalized_value_eq_identity_value C 2 ((hp1.mul (((exists_normalized_moment_derivative.mul (constant_matrix_degree_zero y)).mul hp1).polynomial_expression_bound_map_of_monomials p)).mul exists_normalized_moment_derivative) (fun z hz γ hγ => by
      have ist_101 := (row γ hγ).2
      have ite_101 := mul_eq_one_comm.1 ist_101
      have ite_102 : algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ⁻¹) = upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)) := (left_inv_eq_right_inv ist_101 (by
        rw [← algebraic_descent_mul (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← integral_matrix_mul,
          mul_inv_cancel, integral_matrix_one, descent_one_1])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [ite_102, Matrix.inv_eq_right_inv ist_101] at f2
      rw [Matrix.inv_eq_right_inv ite_101] at f1
      rw [pm z hz γ hγ, transform_mul_rev]
      generalize upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)) = x' at *
      generalize algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z int_109 => by
          have t1 := (hp (x' * Y * x)).2 Z int_109
          have t2 := (hp Y).2 _ (f1 Z int_109)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests z.1) * y * (algebraic_descent_of_valuation_tests z.1 * x) = x' * (upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests z.1) * y * algebraic_descent_of_valuation_tests z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', ite_101, Matrix.one_mul]) hz h0
    rwa [descent_one_1, transform_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have shifted_commutator_sandwich_eq_zero := ad_mul_vec_eq_inclusion_mul_ad_mul_projection 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [to_complex_one, Matrix.mul_one] at shifted_commutator_sandwich_eq_zero
  have mul_106 := mul_eq_one_comm.1 shifted_commutator_sandwich_eq_zero
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : matrix_function_degree_condition 1 fun c : upper_half_plane_relation (g + r) ℂ => c := coordinate_entry_hom
    have h2 := normalized_value_eq_identity_value C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (constant_matrix_degree_zero _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (integral_matrix_mem_symplectic_group ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection y hy, Matrix.mul_assoc, mul_106, Matrix.mul_one]
  · have h1 := scaled_product_le_scaled_sq (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1) * a * upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv shifted_commutator_sandwich_eq_zero]
    generalize upper_half_plane_transform_1 (algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1)) = x' at *
    generalize algebraic_descent_of_valuation_tests (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, mul_106, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
