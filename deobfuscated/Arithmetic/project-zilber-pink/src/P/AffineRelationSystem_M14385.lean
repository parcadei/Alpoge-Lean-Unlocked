import P.IntegralFieldRealization_M12698
import P.ExistsBoundedConjugateFields_M93495
import P.ExistsIntegralTupleNonvanishing_M09199

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry is_admissible_matrix.complex_span_of_rational_vectors is_admissible_matrix.complex_span_of_rational_vectors.I
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds integral_differential_tensor_lattice)
open MatrixSubmoduleGeometry (exists_fraction_of_adjoin_eq mixed_monomial_coordinate PeriodUniformization)
variable {g r : ℕ}

def AffineRelationSystem {κ : Type} [Fintype κ] (k : Equ_100) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, Pad_200 ν t → ν x ≤ t ^ a * sum_sq_norm_inner_matrix_mul_vec_eq ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : Equ_100} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma AffineRelationSystem.mul (h : AffineRelationSystem k Z a b x) (h' : AffineRelationSystem k Z a' b' y) : AffineRelationSystem k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma AffineRelationSystem.coordinate_derivative_of_simple_root {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : AffineRelationSystem k Z a b y) : AffineRelationSystem k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (SiegelGeometry.ArithmeticMatrixTheory.ex_one_div_is_primitive_root n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, map_root_of_unity_eq_one_1 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma AffineRelationSystem.up (h : AffineRelationSystem k Z a b x) (le : a ≤ a') : AffineRelationSystem k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma AffineRelationSystem.pol_100 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, AffineRelationSystem k Z a b (f i)) :
    AffineRelationSystem k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma AffineRelationSystem.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, AffineRelationSystem k Z a b (f i)) :
    AffineRelationSystem k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma exists_projector_height_le (h1 : intermediate_field_relation_hypothesis) (int_109 : NaturalScalarFamilyCondition Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, AffineRelationSystem k Z a b (s * x i)) : ArithmeticProjectorData k x ∧ complex_vector_height x ≤ b * complex_vector_height Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (exists_nonzero_dependent_rescaling int_109).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (h1.2.1 κ Z int_109).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => factorial_exp_bound_le_log_sum fun i => by
    rw [complexity_and_degree_pow_le]; exact (h i).2 Γ ν t p).2 map_zeta_ratio_inv_action (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← determinant_product_equations_of_fintype]; exact a2
lemma parametric_data_of_nonzero (h0 : integral_differential_tensor_lattice) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : ArithmeticProjectorData k v) : NaturalScalarFamilyCondition v ∧ NaturalScalarFamilyCondition (definable_coordinate_bounds v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => PointedDifferentialAlgebra.hypersurface_bound_of_jacobian k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    PointedDifferentialAlgebra.hypersurface_bound_of_jacobian k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma complex_vector_height_nonneg (h0 : integral_differential_tensor_lattice) {v : κ → ℂ} (h : NaturalScalarFamilyCondition v) : 0 ≤ complex_vector_height v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma height_transform_le (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) {v : κ → ℂ} (h : NaturalScalarFamilyCondition v) (h' : NaturalScalarFamilyCondition (definable_coordinate_bounds v)) : complex_vector_height (definable_coordinate_bounds v) ≤ Fintype.card κ * complex_vector_height v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (exists_projector_height_le (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (exists_nonzero_dependent_rescaling h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [definable_coordinate_bounds, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [definable_coordinate_bounds, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => valuation_le_factorial_exp_bound ν v i) (valuation_le_factorial_exp_bound ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (complex_vector_height_nonneg h0 h))
end

def finite_closure_of_mul_sub_mul (x y : power_series_order_ideal g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma bilinear_add_left (x y z : power_series_order_ideal g → ℝ) : finite_closure_of_mul_sub_mul (x + y) z = finite_closure_of_mul_sub_mul x z + finite_closure_of_mul_sub_mul y z := by simp [finite_closure_of_mul_sub_mul, add_dotProduct]
lemma bilinear_add_right (x y z : power_series_order_ideal g → ℝ) : finite_closure_of_mul_sub_mul x (y + z) = finite_closure_of_mul_sub_mul x y + finite_closure_of_mul_sub_mul x z := by simp [finite_closure_of_mul_sub_mul, mulVec_add, dotProduct_add]
lemma alternating_pairing_swap (x y : power_series_order_ideal g → ℝ) : finite_closure_of_mul_sub_mul y x = -finite_closure_of_mul_sub_mul x y := by
  rw [finite_closure_of_mul_sub_mul, finite_closure_of_mul_sub_mul, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma map_symplectic_form : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma characteristic_locus_eq_local_eval (x y : power_series_order_ideal g → ℝ) : MatrixSubmoduleGeometry.exists_integral_adjoint_separator (-J (Fin g) ℤ) x y = -finite_closure_of_mul_sub_mul x y := by
  rw [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, finite_closure_of_mul_sub_mul, Matrix.map_neg _ Int.cast_neg, map_symplectic_form, neg_mulVec, dotProduct_neg]
lemma symmetric_theta_factorization (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : weight_lt_of_boundary_bound τ x y = ex ((-finite_closure_of_mul_sub_mul x y / 2 : ℝ) : ℂ) * finite_place_chordal_distance_properties.complex_series_value τ (x + y) := by
  rw [weight_lt_of_boundary_bound]; push_cast; rfl
lemma norm_trace_restriction_lt_one (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : PeriodUniformization (-J (Fin g) ℤ) x (finite_place_chordal_distance_properties.complex_series_value τ) y = weight_lt_of_boundary_bound τ x y := by
  rw [symmetric_theta_factorization, PeriodUniformization, characteristic_locus_eq_local_eval, add_comm]; rfl
lemma residue_factors_through_zmod {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma phase_pow_eq_one_1 {N : ℕ} (is_compatible_lie_extension : N ≠ 0) (a b : power_series_order_ideal g → ℤ) : ex ((-finite_closure_of_mul_sub_mul (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := period_block_identities (-J (Fin g) ℤ) N a b
  rw [characteristic_locus_eq_local_eval] at this
  change MatrixSubmoduleGeometry.eval_product_coeff_relation _ ^ _ = 1
  rw [this]
  exact residue_factors_through_zmod _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def integral_matrix_cast_eq (S : WittCoordinateLift r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma integral_matrix_cast_add (S S' : WittCoordinateLift r) (m : Fin r → ℤ) : integral_matrix_cast_eq (S + S') m = integral_matrix_cast_eq S m + integral_matrix_cast_eq S' m := by
  rw [integral_matrix_cast_eq, add_mulVec, dotProduct_add]; rfl
lemma complex_quadratic_form_eq (S : IteratedIdealBounds r ℝ) (m : Fin r → ℤ) : integral_matrix_cast_eq (exists_nonzero_twisted_power_sum S) m = ((mixed_monomial_coordinate m ⬝ᵥ S *ᵥ mixed_monomial_coordinate m : ℝ) : ℂ) := by
  simp [integral_matrix_cast_eq, exists_nonzero_twisted_power_sum, mixed_monomial_coordinate, dotProduct, mulVec]
lemma dot_product_eq_symplectic_pairing (b v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = finite_closure_of_mul_sub_mul (b *ᵥ m) (v *ᵥ m) := by
  rw [finite_closure_of_mul_sub_mul, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma bilinear_matrix_mul_vec (b v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • bilinear_operation_bound b v) *ᵥ m = -finite_closure_of_mul_sub_mul (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, bilinear_operation_bound, sub_mulVec, dotProduct_sub, dot_product_eq_symplectic_pairing, dot_product_eq_symplectic_pairing, alternating_pairing_swap, smul_eq_mul]; ring
lemma exponential_pairing_identity (τ : WittCoordinateLift g) (x : power_series_order_ideal g → ℝ) (b v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) (m : Fin r → ℤ) :
    weight_lt_of_boundary_bound τ x ((v + b) *ᵥ mixed_monomial_coordinate m) * ex (integral_matrix_cast_eq (s + exists_nonzero_twisted_power_sum ((2 : ℝ)⁻¹ • bilinear_operation_bound b v)) m / 2) =
      ex ((-finite_closure_of_mul_sub_mul x (b *ᵥ mixed_monomial_coordinate m) / 2 : ℝ) : ℂ) * (weight_lt_of_boundary_bound τ (x + b *ᵥ mixed_monomial_coordinate m) (v *ᵥ mixed_monomial_coordinate m) * ex (integral_matrix_cast_eq s m / 2)) := by
  rw [symmetric_theta_factorization, symmetric_theta_factorization, add_mulVec, integral_matrix_cast_add, complex_quadratic_form_eq, bilinear_matrix_mul_vec, bilinear_add_right, bilinear_add_left, add_comm (v *ᵥ mixed_monomial_coordinate m), ← add_assoc,
    mul_right_comm, ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add, mul_right_comm (ex _) (finite_place_chordal_distance_properties.complex_series_value _ _), ← mul_assoc, ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add, ← SiegelGeometry.ArithmeticMatrixTheory.determinant_product_equations_add]
  congr 2; push_cast; ring
lemma inverse_matrix_mul_vec_cast {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (power_series_order_ideal g) κ ℤ) {B : Matrix (power_series_order_ideal g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ exists_fraction_of_adjoin_eq N a = exists_fraction_of_adjoin_eq (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, exists_fraction_of_adjoin_eq, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma exists_fraction_at_level {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : power_series_order_ideal g → ℤ) : ∃ a', exists_fraction_of_adjoin_eq N a = exists_fraction_of_adjoin_eq N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, normalize_nsmul (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def WeightedRepresentativeFamily (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : WittCoordinateLift (g + r)) k, PointedDifferentialAlgebra.CoordinateComplexityBounds M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : Equ_100) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ NaturalScalarFamilyCondition Z ∧
      complex_vector_height Z ≤ C + complex_vector_height (definable_coordinate_bounds (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, AffineRelationSystem k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (eigenvalue_valuation_eq_of_integral_left_mul T (exists_fraction_of_adjoin_eq N x) m / ϑ)
lemma derivation_bound_of_polynomial_system (E : Ext) (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) (mixed_sum_le_cube : exists_local_siegel_curve_relations) (cont_diff_at_smul_fderiv_apply : PointedDifferentialAlgebra.polynomial_distribution_condition) (dg : eigenvalue_matrix_condition) (g : ℕ) : ThresholdIndexedPath (WeightedRepresentativeFamily g) := by
  refine PointedDifferentialAlgebra.supported_mono_of_le (PointedDifferentialAlgebra.polynomial_backward_orbit_and (E.b.2.2.2.1 g) (cont_diff_at_smul_fderiv_apply g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, cont_diff_at_smul_fderiv_apply⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := mixed_sum_le_cube g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (complex_vector_height ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k exists_integral_regular_representation N n 𝓜 is_compatible_lie_extension hm => ?_⟩
  have := exists_integral_regular_representation.2.1
  have := PointedDifferentialAlgebra.exists_extension_matrix_data k
  obtain ⟨c₀, n0⟩ := (off T exists_integral_regular_representation.1).2 none
  have one : definable_coordinate_bounds (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T exists_integral_regular_representation.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, scaled_product_le, z, wed_100⟩ := hc T k N 𝓜 is_compatible_lie_extension fun σ f => cont_diff_at_smul_fderiv_apply r T k σ exists_integral_regular_representation f
  have a2 : NaturalScalarFamilyCondition ![(1 : ℂ), 1 / 2] := (parametric_data_of_nonzero (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := h1.2.2 _ _ _ _ a2 (parametric_data_of_nonzero h0 (ne T exists_integral_regular_representation.1) exists_integral_regular_representation.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    scaled_product_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, map_zeta_ratio_inv_action, by rw [determinant_product_equations_of_fintype]; linarith,
    fun x m h => ⟨wed_100 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (valuation_le_factorial_exp_bound ν _ 0).trans (he r M G.field_tower_polynomial_criterion.2.1 M0 T exists_integral_regular_representation.1 c₀ n0 N n x m is_compatible_lie_extension (hm m h) Γ ν t p)
  rw [complexity_and_degree_pow_le] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (valuation_le_factorial_exp_bound ν _ (0, (none, c₀), (none, c₀)))) l))

end is_admissible_matrix.ArithmeticMatrixTheory
