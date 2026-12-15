import P.EtaleSolutionProductRatio_M07441

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry

namespace ComplexStructures
variable {g : ℕ}

def bounded_constant (v : power_series_order_ideal g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def complex_structure_intertwine (v : power_series_order_ideal g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem scale_eq_period_matrix_mul_vec (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) : eve_101 τ v = bounded_constant v - τ *ᵥ complex_structure_intertwine v := by
  funext i
  simp [eve_101, bounded_constant, complex_structure_intertwine, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem norm_identity_eq_dot_product (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) : mem_of_automorphic_norm_identity τ v = complex_structure_intertwine v ⬝ᵥ eve_101 τ v := rfl

theorem re_mul_vec_real (τ : WittCoordinateLift g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem im_mul_vec_real (τ : WittCoordinateLift g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem is_unit_det_im {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem surjective_scale_map {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : Function.Surjective (eve_101 τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (is_unit_det_im h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [scale_eq_period_matrix_mul_vec]
  have e : complex_structure_intertwine (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, re_mul_vec_real]
    simp [bounded_constant, b]
  · rw [Pi.sub_apply, sub_im, e, im_mul_vec_real, ha]
    simp [bounded_constant]

theorem cast_mul_vec_zmod (γ : upper_half_plane_relation g ℤ) (v : power_series_order_ideal g → ℝ) :
    (fun i => ((toR (exists_derivation_over_algebraic_extension γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, exists_derivation_over_algebraic_extension, mulVec, dotProduct]

theorem map_int_symplectic_form_1 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem symplectic_block_identities_1 (γ : GermExpressionBound g) {A B C D : WittCoordinateLift g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have commuting_matrix_polynomial_relation : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix commuting_matrix_polynomial_relation
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, map_int_symplectic_form_1, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem arithmetic_action_mem (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem is_unit_det_den (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem addition_formula_derivatives (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : WittCoordinateLift g) (-τ) =
      fromCols (1 : WittCoordinateLift g) (-arithmeticAction_1 γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := is_unit_det_den h2 γ h
  have hs : (arithmeticAction_1 γ.1 τ)ᵀ = arithmeticAction_1 γ.1 τ := (arithmetic_action_mem h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : WittCoordinateLift g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := symplectic_block_identities_1 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : arithmeticAction_1 γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [arithmeticAction_1, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize arithmeticAction_1 γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have shifted_commutator_sandwich_eq_zero : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have bracket_quadratic_form_le : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, spe_100]; simp
  have definable_formula_exists_arrays : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, finite_prime_condition_of_max_valuation_diff, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv bracket_quadratic_form_le]; noncomm_ring
  · rw [← definable_formula_exists_arrays, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem scale_map_equivariant (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) :
    transform_period_vector γ.1 τ (eve_101 τ v) = eve_101 (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) := by
  rw [transform_period_vector, eve_101, eve_101, mulVec_mulVec, addition_formula_derivatives h2 γ h, ← mulVec_mulVec, ← cast_mul_vec_zmod]


theorem eval_add_eq_mul (x y : ℂ) : eval_product_coeff_relation (x + y) = eval_product_coeff_relation x * eval_product_coeff_relation y := by
  rw [eval_product_coeff_relation, eval_product_coeff_relation, eval_product_coeff_relation, ← Complex.exp_add]; ring_nf

theorem product_coefficient_zero : eval_product_coeff_relation 0 = 1 := by simp [eval_product_coeff_relation]

theorem product_coefficient_eq_one (n : ℤ) : eval_product_coeff_relation n = 1 := by
  rw [eval_product_coeff_relation]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem norm_eval_product_coeff_relation_eq_exp (w : ℂ) : ‖eval_product_coeff_relation w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [eval_product_coeff_relation, Complex.norm_exp]; congr 1; simp [mul_re]

theorem decomposition_coeff_scale (m : ℕ) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) :
    f τ (eve_101 τ v) = transform_germ_unique m f τ v * eval_product_coeff_relation (m * mem_of_automorphic_norm_identity τ v) := by
  rw [transform_germ_unique, mul_assoc, ← eval_add_eq_mul, neg_add_cancel, product_coefficient_zero, mul_one]

theorem period_quadratic_correction (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) :
    mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) =
      eve_101 τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ eve_101 τ v + mem_of_automorphic_norm_identity τ v := by
  have hd := is_unit_det_den h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : WittCoordinateLift g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : complex_structure_intertwine (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v) = C *ᵥ bounded_constant v + D *ᵥ complex_structure_intertwine v := by
    funext j
    have := congrFun (cast_mul_vec_zmod γ.1 v) (.inr j)
    rw [complex_structure_intertwine, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ bounded_constant v + D *ᵥ complex_structure_intertwine v = C *ᵥ eve_101 τ v + den γ.1 τ *ᵥ complex_structure_intertwine v := by
    rw [scale_eq_period_matrix_mul_vec, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [norm_identity_eq_dot_product, norm_identity_eq_dot_product, ← scale_map_equivariant h2 γ h, transform_period_vector, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ eve_101 τ v)]

theorem complex_coordinate_sub_int (v : power_series_order_ideal g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    complex_structure_intertwine (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = complex_structure_intertwine v - fun i => (a₀ i : ℂ) := by
  funext i; simp [complex_structure_intertwine, sub_eq_add_neg]

theorem projection_add_lattice (v : power_series_order_ideal g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    bounded_constant (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = bounded_constant v + fun i => (b₀ i : ℂ) := by
  funext i; simp [bounded_constant]

theorem period_translation_formula (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    eve_101 τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      eve_101 τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [scale_eq_period_matrix_mul_vec, scale_eq_period_matrix_mul_vec, complex_coordinate_sub_int, projection_add_lattice, mulVec_sub]; abel

theorem symplectic_pairing_sum (l v : power_series_order_ideal g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem theta_exponent_shift_1 {τ : WittCoordinateLift g} (hτ : τᵀ = τ) (m : ℕ) (v : power_series_order_ideal g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • eve_101 τ v))) +
      -((m : ℂ) * mem_of_automorphic_norm_identity τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * mem_of_automorphic_norm_identity τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ complex_structure_intertwine v) = complex_structure_intertwine v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ complex_structure_intertwine v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ bounded_constant v := by
    rw [symplectic_pairing_sum]; simp [dotProduct, complex_structure_intertwine, bounded_constant, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [norm_identity_eq_dot_product, norm_identity_eq_dot_product, scale_eq_period_matrix_mul_vec, scale_eq_period_matrix_mul_vec, complex_coordinate_sub_int, projection_add_lattice, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (complex_structure_intertwine v) (fun i => (b₀ i : ℂ))

theorem exponential_translate_factor (m X Y F d : ℂ) : d * eval_product_coeff_relation (m * X) * F * eval_product_coeff_relation (-(m * (X + Y))) = d * (F * eval_product_coeff_relation (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, eval_add_eq_mul]
  have := eval_add_eq_mul (m * X) (-(m * X))
  rw [add_neg_cancel, product_coefficient_zero] at this
  linear_combination (-(d * F * eval_product_coeff_relation (-(m * Y)))) * this

theorem exponential_mul_factor {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : eval_product_coeff_relation P * F * eval_product_coeff_relation Q = eval_product_coeff_relation R * (F * eval_product_coeff_relation S) := by
  have : eval_product_coeff_relation P * eval_product_coeff_relation Q = eval_product_coeff_relation R * eval_product_coeff_relation S := by rw [← eval_add_eq_mul, ← eval_add_eq_mul, h, eval_add_eq_mul (R + S), product_coefficient_eq_one, mul_one]
  linear_combination F * this

theorem exponential_product_transform {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : eval_product_coeff_relation R * F * eval_product_coeff_relation Q = eval_product_coeff_relation P * (F * eval_product_coeff_relation S) := by
  have : eval_product_coeff_relation R * eval_product_coeff_relation Q = eval_product_coeff_relation P * eval_product_coeff_relation S := by
    rw [← eval_add_eq_mul, ← eval_add_eq_mul, show P + S = R + Q + n by linear_combination h, eval_add_eq_mul (R + Q), product_coefficient_eq_one, mul_one]
  linear_combination F * this

theorem imaginary_part_eq_neg_matrix_vector (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) :
    (fun i => (eve_101 τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [scale_eq_period_matrix_mul_vec, Pi.sub_apply, sub_im, show complex_structure_intertwine v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, im_mul_vec_real]
  simp [bounded_constant]

theorem imaginary_period_pairing (τ : WittCoordinateLift g) (v : power_series_order_ideal g → ℝ) : (mem_of_automorphic_norm_identity τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (eve_101 τ v i).im := by
  simp [norm_identity_eq_dot_product, complex_structure_intertwine, dotProduct, Complex.im_sum]

theorem imaginary_quadratic_identity {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) :
    (fun i => (eve_101 τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (eve_101 τ v i).im) = -(mem_of_automorphic_norm_identity τ v).im := by
  rw [imaginary_period_pairing, imaginary_part_eq_neg_matrix_vector, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (is_unit_det_im h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem exists_section_derivative_matrix (h2 : nondegenerate_matrix_conditions) (Γ : Subgroup (GermExpressionBound g)) (k m : ℕ) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) :
    HolomorphicJacobiData Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ exi_130 g} ∧ jacobi_transformation_law Γ k m (transform_germ_unique m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [transform_germ_unique, transform_germ_unique, ← scale_map_equivariant h2 γ h, hf.inv γ hγ τ h, period_quadratic_correction h2 γ h v, exponential_translate_factor]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [transform_germ_unique, transform_germ_unique, period_translation_formula, hf.exists_monic_annihilator_of_commute τ h (eve_101 τ v) a₀ b₀]
      exact exponential_mul_factor _ _ (theta_exponent_shift_1 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (eve_101 (arithmeticAction_1 γ.1 τ) v)
      rw [imaginary_quadratic_identity (arithmetic_action_mem h2 γ h)] at hb
      rw [transform_germ_unique, norm_mul, norm_eval_product_coeff_relation_eq_exp]
      have e1 : (-((m : ℂ) * mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v)).im = -(m * (mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := surjective_scale_map h z
      rw [scale_map_equivariant h2 γ h v, decomposition_coeff_scale m f (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ v), hi γ hγ τ h v, decomposition_coeff_scale m f τ v, period_quadratic_correction h2 γ h v,
        mul_add, eval_add_eq_mul]
      ring
    · obtain ⟨v, rfl⟩ := surjective_scale_map h z
      rw [← period_translation_formula τ v a₀ b₀, decomposition_coeff_scale m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        decomposition_coeff_scale m f τ v]
      exact exponential_product_transform _ _ (theta_exponent_shift_1 h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := surjective_scale_map (arithmetic_action_mem h2 γ h) z
      have wed_100 := hC τ h hp v
      rw [imaginary_quadratic_identity (arithmetic_action_mem h2 γ h), decomposition_coeff_scale m f (arithmeticAction_1 γ.1 τ) v, norm_mul, norm_eval_product_coeff_relation_eq_exp]
      have e1 : ((m : ℂ) * mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v).im = m * (mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v).im := by simp
      rw [e1]
      generalize (mem_of_automorphic_norm_identity (arithmeticAction_1 γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right wed_100 (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end ComplexStructures

theorem differential_condition_of_nondegenerate (h2 : nondegenerate_matrix_conditions) : polynomial_differential_condition_6 := fun _ =>
  ⟨fun _ h => ⟨ComplexStructures.surjective_scale_map h, fun γ v => ComplexStructures.scale_map_equivariant h2 γ h v⟩, fun Γ k m f => ComplexStructures.exists_section_derivative_matrix h2 Γ k m f⟩

end is_admissible_matrix.subfield_descent
