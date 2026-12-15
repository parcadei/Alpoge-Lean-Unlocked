import P.EvalProductCoeffRelation_M08029
import P.TrdegOfIndependentCoordinatePolynomial_M63759

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def valuation_nat_eq_one_of_comap_eq {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem kronecker_one_mul_vec {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * valuation_nat_eq_one_of_comap_eq Y = valuation_nat_eq_one_of_comap_eq (X * Y) := by
  ext ⟨i, j⟩ u; simp [valuation_nat_eq_one_of_comap_eq, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem trace_transpose_product_cast (X Y : Matrix ι ι ℚ) : ((valuation_nat_eq_one_of_comap_eq Xᵀ)ᵀ * valuation_nat_eq_one_of_comap_eq Y).trace = (X * Y).trace := by
  simp only [trace, diag, valuation_nat_eq_one_of_comap_eq, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem exists_integral_regular_representation (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), satisfies_polynomial_system_1 B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, satisfies_polynomial_system_1 (B' * (finite_type_countable_fibre_relations w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, satisfies_polynomial_system_1 z → ∃ w ∈ O, B * z = valuation_nat_eq_one_of_comap_eq (finite_type_countable_fibre_relations w)) ∧ satisfies_polynomial_system_1 (B' * valuation_nat_eq_one_of_comap_eq 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := exists_kernel_vector_or_bounded_multiplier ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have is_compatible_lie_extension : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • finite_type_countable_fibre_relations C) * finite_type_countable_fibre_relations B = 1 := by
    rw [Matrix.smul_mul, ← map_int_matrix_mul_1, b, fibre_relations_nsmul, matrix_transfer_one, inv_smul_smul₀ is_compatible_lie_extension]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → satisfies_polynomial_system_1 (((N : ℚ)⁻¹ • finite_type_countable_fibre_relations C) * finite_type_countable_fibre_relations X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, map_int_matrix_mul_1, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact integer_matrix_satisfies_system _
  refine ⟨n, finite_type_countable_fibre_relations B, (N : ℚ)⁻¹ • finite_type_countable_fibre_relations C, integer_matrix_satisfies_system _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← map_int_matrix_mul_1, a, fibre_relations_nsmul, matrix_transfer_one, inv_smul_smul₀ is_compatible_lie_extension]
  · have : finite_type_countable_fibre_relations w ⊗ₖ (1 : Matrix ι ι ℚ) = finite_type_countable_fibre_relations (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [finite_type_countable_fibre_relations, one_apply]
    rw [this, Matrix.mul_assoc, ← map_int_matrix_mul_1]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (kronecker_one_mul_vec w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← map_int_matrix_mul_1]; rfl⟩
  · rw [← matrix_transfer_one]; exact key Unit (valuation_nat_eq_one_of_comap_eq 1) fun _ => O.one_mem

theorem exists_symplectic_change_of_basis {G : ℕ} (f : power_series_order_ideal G ≃ ι) {Q : Matrix ι (power_series_order_ideal G) ℚ} {Q' : Matrix (power_series_order_ideal G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (h_mem_2487 : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← h_mem_2487]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev preserves_product_and_polynomial (g : ℕ) := power_series_order_ideal g × scalar_condition_1
abbrev BoundedCentralizerWitness (g : ℕ) := Fintype.card (Fin g × preserves_product_and_polynomial g)
def f670928 (g : ℕ) : Fin (BoundedCentralizerWitness g) ≃ Fin g × preserves_product_and_polynomial g := (Fintype.equivFin _).symm

theorem rational_submodule_coefficient_relation (O : Subring (upper_half_plane_relation g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (BoundedCentralizerWitness g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → satisfies_polynomial_system_1 (α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ (exists_derivation_over_algebraic_extension w) * α⁻¹)) ∧
      (∀ Y, satisfies_polynomial_system_1 (α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y * α⁻¹) → ∃ w ∈ O, exists_derivation_over_algebraic_extension w = Y) ∧
      ∀ A : upper_half_plane_relation g ℤ, ∃ A' : upper_half_plane_relation (BoundedCentralizerWitness g) ℤ, ∀ Y, (exists_derivation_over_algebraic_extension A' * (α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y * α⁻¹)).trace = (exists_derivation_over_algebraic_extension A * Y).trace := by
  obtain ⟨n, B, B', z, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := exists_integral_regular_representation O hN h
  have polynomial_matrix_data_1 : ∀ {μ : Type} (X : Matrix (power_series_order_ideal g × power_series_order_ideal g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, evr_100, Matrix.one_mul]
  obtain ⟨y₀, auxiliary_height_bound, hlo_149⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, satisfies_polynomial_system_1 y₀ ∧ B * y₀ = valuation_nat_eq_one_of_comap_eq (1 : upper_half_plane_relation g ℚ) := ⟨_, auxiliary_height_bound, polynomial_matrix_data_1 _⟩
  have ideal_polynomial_data : ∀ {μ : Type} (X : Matrix (power_series_order_ideal g × power_series_order_ideal g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, evr_100, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : upper_half_plane_relation g ℚ) (Z : Matrix (power_series_order_ideal g × power_series_order_ideal g) μ ℚ), (X ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * ((Y ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, p, i, zp, sum_imaginary_smul_eq, normal_level_polynomial_bound, -⟩ := exists_period_isogeny_data_1 (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * B'ᵀ) ((z.trdeg_of_independent_coordinate_polynomials.mul ((show satisfies_polynomial_system_1 (J (Fin g) ℚ) by rw [← rationalize_integral_lattice]; exact integer_matrix_satisfies_system _).exists_bounded_integer_kernel_generators identity_satisfies_system)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : upper_half_plane_relation g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : upper_half_plane_relation g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, trace_ad_mul_ad_eq_dot_product, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, ideal_polynomial_data, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, blm_100])
  have r : ∀ (C : Matrix (Fin n) (power_series_order_ideal g × power_series_order_ideal g) ℚ) (R : Matrix (power_series_order_ideal G) (Fin n × scalar_condition_1) ℚ)
      (X : Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) ℚ),
      R * (C ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * (X ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * ((B ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = BoundedCentralizerWitness g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays, trace_one, trace_one, Nat.cast_inj] at t1
    rw [evr_100, blm_100, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [BoundedCentralizerWitness, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : upper_half_plane_relation g ℚ, ((Y ⊗ₖ (1 : upper_half_plane_relation g ℚ)) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)).submatrix
      ((eval_product_coeff_relation (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) ((eval_product_coeff_relation (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) =
        det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y := fun Y => by
    rw [det_transform_identity, ← one_kronecker_one (m := power_series_order_ideal g) (n := scalar_condition_1)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := exists_symplectic_change_of_basis ((eval_product_coeff_relation (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, blm_100, one_kronecker_one, Matrix.mul_one, definable_formula_exists_arrays] at this)
    ((d _).trans (reindex_symplectic_form _ _)) (by rw [transpose_mul, trace_ad_mul_ad_eq_dot_product, transpose_one, r, eva_104])
  have a3 : ∀ Y, α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : upper_half_plane_relation g ℚ)) * B) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have le_one_sub_inv_mul : ∀ Y : upper_half_plane_relation g ℚ, B * (p * (α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y * α⁻¹) * i * y₀) = valuation_nat_eq_one_of_comap_eq Y := fun Y => by
    rw [a3, normal_level_polynomial_bound]; simp only [Matrix.mul_assoc, polynomial_matrix_data_1, hlo_149, kronecker_one_mul_vec, mul_one]
  refine ⟨α, a1, fun w tez_100 twm_100 => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine definable_exists_finite_coefficient_data _ (def_100 w tez_100) ?_
    have := (def_100 _ twm_100).trdeg_of_independent_coordinate_polynomials
    rw [map_int_matrix_mul_1, map_int_matrix_mul_1, fibre_relation_neg, rationalize_integral_lattice, show finite_type_countable_fibre_relations wᵀ = (exists_derivation_over_algebraic_extension w)ᵀ from rfl] at this
    simpa only [transpose_mul, trace_ad_mul_ad_eq_dot_product, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, polynomial_matrix_data_1, km] using this
  · obtain ⟨w, tez_100, twm_100⟩ := par_102 _ (((zp.mul y).mul sum_imaginary_smul_eq).mul auxiliary_height_bound)
    rw [le_one_sub_inv_mul] at twm_100
    exact ⟨w, tez_100, by ext a b; exact (congrFun (congrFun twm_100 (a, b)) ()).symm⟩
  · have projective_filtration_family : satisfies_polynomial_system_1 (valuation_nat_eq_one_of_comap_eq (exists_derivation_over_algebraic_extension A)ᵀ)ᵀ := fun _ _ => integer_matrix_satisfies_system A _ _
    obtain ⟨A', e⟩ := ((sum_imaginary_smul_eq.mul auxiliary_height_bound).mul (projective_filtration_family.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← trace_transpose_product_cast (exists_derivation_over_algebraic_extension A), ← le_one_sub_inv_mul Y, show exists_derivation_over_algebraic_extension A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end finite_scale_index.ClosedProjectiveEmbedding
