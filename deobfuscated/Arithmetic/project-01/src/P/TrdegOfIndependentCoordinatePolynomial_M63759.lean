import P.ExistsSplitMapLagrangianKernel_M58814

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def satisfies_polynomial_system_1 (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def finite_type_countable_fibre_relations (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem integer_matrix_satisfies_system (A : Matrix a b ℤ) : satisfies_polynomial_system_1 (finite_type_countable_fibre_relations A) := fun i j => ⟨A i j, rfl⟩
theorem satisfies_polynomial_system_1.ex {A : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) : ∃ B, finite_type_countable_fibre_relations B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem satisfies_polynomial_system_1.add {A B : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) (h' : satisfies_polynomial_system_1 B) : satisfies_polynomial_system_1 (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem satisfies_polynomial_system_1.fg_adjoin_and_is_transcendence_basis {A B : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) (h' : satisfies_polynomial_system_1 B) : satisfies_polynomial_system_1 (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem satisfies_polynomial_system_1.exi_106 {A : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) : satisfies_polynomial_system_1 (-A) := fun i j => neg_mem (h i j)
theorem satisfies_polynomial_system_1.trdeg_of_independent_coordinate_polynomials {A : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) : satisfies_polynomial_system_1 Aᵀ := fun i j => h j i
theorem satisfies_polynomial_system_1.cont_diff_at_smul_fderiv_apply {A : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) (e : c → a) (f : d → b) : satisfies_polynomial_system_1 (A.submatrix e f) := fun _ _ => h _ _
theorem satisfies_polynomial_system_1.smul {A : Matrix a b ℚ} (h : satisfies_polynomial_system_1 A) (n : ℕ) : satisfies_polynomial_system_1 ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem satisfies_polynomial_system_1.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : satisfies_polynomial_system_1 A) (h' : satisfies_polynomial_system_1 B) : satisfies_polynomial_system_1 (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem satisfies_polynomial_system_1.exists_bounded_integer_kernel_generators {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : satisfies_polynomial_system_1 A) (h' : satisfies_polynomial_system_1 B) : satisfies_polynomial_system_1 (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem zero_satisfies_polynomial_system : satisfies_polynomial_system_1 (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem identity_satisfies_system [DecidableEq a] : satisfies_polynomial_system_1 (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem polynomial_system_from_blocks {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : satisfies_polynomial_system_1 A) (h2 : satisfies_polynomial_system_1 B)
    (h3 : satisfies_polynomial_system_1 C) (h4 : satisfies_polynomial_system_1 D) : satisfies_polynomial_system_1 (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem exists_nat_smul_matrix [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ satisfies_polynomial_system_1 ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact integer_matrix_satisfies_system _
theorem map_int_matrix_mul_1 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : finite_type_countable_fibre_relations (A * B) = finite_type_countable_fibre_relations A * finite_type_countable_fibre_relations B := by
  ext i j; simp [finite_type_countable_fibre_relations, mul_apply]
theorem matrix_transfer_one [DecidableEq a] : finite_type_countable_fibre_relations (1 : Matrix a a ℤ) = 1 := by ext i j; simp [finite_type_countable_fibre_relations, one_apply]
theorem fibre_count_add (A B : Matrix a b ℤ) : finite_type_countable_fibre_relations (A + B) = finite_type_countable_fibre_relations A + finite_type_countable_fibre_relations B := by ext i j; simp [finite_type_countable_fibre_relations]
theorem fibre_relation_neg (A : Matrix a b ℤ) : finite_type_countable_fibre_relations (-A) = -finite_type_countable_fibre_relations A := by ext i j; simp [finite_type_countable_fibre_relations]
theorem fibre_relations_nsmul (n : ℕ) (A : Matrix a b ℤ) : finite_type_countable_fibre_relations (n • A) = (n : ℚ) • finite_type_countable_fibre_relations A := by
  ext i j; rw [finite_type_countable_fibre_relations, finite_type_countable_fibre_relations, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem matrix_transfer_injective {A B : Matrix a b ℤ} (h : finite_type_countable_fibre_relations A = finite_type_countable_fibre_relations B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem rationalize_integral_lattice [DecidableEq a] : finite_type_countable_fibre_relations (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, finite_type_countable_fibre_relations, one_apply]
theorem trace_ad_mul_ad_eq_dot_product {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_inverse_polynomial_matrices (E E' : Matrix ι ι ℚ) (z : satisfies_polynomial_system_1 E) (z' : satisfies_polynomial_system_1 E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), satisfies_polynomial_system_1 P ∧ satisfies_polynomial_system_1 P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := exists_integral_symplectic_basis E E' (matrix_transfer_injective (by rw [fibre_relation_neg, ← h]; rfl)) (matrix_transfer_injective (by rw [map_int_matrix_mul_1, hi, matrix_transfer_one]))
  exact ⟨G, finite_type_countable_fibre_relations P, finite_type_countable_fibre_relations P', integer_matrix_satisfies_system _, integer_matrix_satisfies_system _, by rw [← map_int_matrix_mul_1, a, matrix_transfer_one], by rw [← map_int_matrix_mul_1, b, matrix_transfer_one],
    by rw [← rationalize_integral_lattice, ← c, map_int_matrix_mul_1, map_int_matrix_mul_1]; rfl⟩

theorem exists_admissible_scale_index (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, satisfies_polynomial_system_1 I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨finite_type_countable_fibre_relations !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], integer_matrix_satisfies_system _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [finite_type_countable_fibre_relations, mul_apply, Fin.sum_univ_four] <;> ring

abbrev scalar_condition_1 := Fin 4 ⊕ Fin 4
theorem exists_complementary_rational_matrices (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix scalar_condition_1 scalar_condition_1 ℚ, (satisfies_polynomial_system_1 p₁ ∧ satisfies_polynomial_system_1 p₂ ∧ satisfies_polynomial_system_1 q₁ ∧ satisfies_polynomial_system_1 q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, ist_101, ite_101⟩ := exists_admissible_scale_index s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨polynomial_system_from_blocks identity_satisfies_system zero_satisfies_polynomial_system z zero_satisfies_polynomial_system, polynomial_system_from_blocks zero_satisfies_polynomial_system zero_satisfies_polynomial_system zero_satisfies_polynomial_system identity_satisfies_system, polynomial_system_from_blocks identity_satisfies_system zero_satisfies_polynomial_system zero_satisfies_polynomial_system zero_satisfies_polynomial_system,
      polynomial_system_from_blocks zero_satisfies_polynomial_system zero_satisfies_polynomial_system z.exi_106 identity_satisfies_system⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, ist_101]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, ite_101]; simp [add_smul]

theorem exists_period_isogeny_data_1 (S S' : Matrix ι ι ℚ) (z : satisfies_polynomial_system_1 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × scalar_condition_1) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × scalar_condition_1) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, satisfies_polynomial_system_1 x → satisfies_polynomial_system_1 (S * x * S') → satisfies_polynomial_system_1 (Q' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), satisfies_polynomial_system_1 p ∧ satisfies_polynomial_system_1 i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × scalar_condition_1) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × scalar_condition_1) ℚ) (q₁ p₂ : Matrix scalar_condition_1 scalar_condition_1 ℚ),
          (satisfies_polynomial_system_1 R ∧ satisfies_polynomial_system_1 R' ∧ satisfies_polynomial_system_1 q₁ ∧ satisfies_polynomial_system_1 p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, matrix_transform_complexity⟩ := exists_nat_smul_matrix S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, t8, t9⟩ := exists_complementary_rational_matrices s
  generalize ((s + 1 : ℕ) : ℚ) = n at matrix_transform_complexity polynomial_criterion_of_valuation_reduction prime_condition_of_torsion_uniformization
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, valuation_of_lie_reduction_1, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, trace_ad_mul_ad_eq_dot_product, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', polynomial_criterion_of_valuation_reduction,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, trace_ad_mul_ad_eq_dot_product, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', prime_condition_of_torsion_uniformization,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := exists_inverse_polynomial_matrices (Pᵀ * (S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((identity_satisfies_system.exi_106.mul matrix_transform_complexity).exists_bounded_integer_kernel_generators unit_equation_ratio_height_le).add (identity_satisfies_system.exi_106.exists_bounded_integer_kernel_generators (map_zeta_ratio_inv_action.trdeg_of_independent_coordinate_polynomials.mul determinant_product_equations_of_fintype))).add
      (identity_satisfies_system.exists_bounded_integer_kernel_generators (determinant_product_equations_of_fintype.trdeg_of_independent_coordinate_polynomials.mul map_zeta_ratio_inv_action))).add (z.exists_bounded_integer_kernel_generators (determinant_product_equations_of_fintype.trdeg_of_independent_coordinate_polynomials.mul determinant_product_equations_of_fintype)))
    (by rw [e2]; exact (((z.trdeg_of_independent_coordinate_polynomials.exists_bounded_integer_kernel_generators (unit_equation_ratio_height_le.mul unit_equation_ratio_height_le.trdeg_of_independent_coordinate_polynomials)).add (identity_satisfies_system.exists_bounded_integer_kernel_generators (unit_equation_ratio_height_le.mul four_tuple_coordinates.trdeg_of_independent_coordinate_polynomials))).add
      (identity_satisfies_system.exi_106.exists_bounded_integer_kernel_generators (four_tuple_coordinates.mul unit_equation_ratio_height_le.trdeg_of_independent_coordinate_polynomials))).add (matrix_transform_complexity.exists_bounded_integer_kernel_generators determinant_product_equations_of_fintype))
    (by
      have : (-S) ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ) = -(S ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, trace_ad_mul_ad_eq_dot_product, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix scalar_condition_1 scalar_condition_1 ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 deformed_anticommutator => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.cont_diff_at_smul_fderiv_apply _ _, r2.cont_diff_at_smul_fderiv_apply _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, unit_equation_ratio_height_le, determinant_product_equations_of_fintype⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, add_le_mul_add_div, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, mul_pow_add_sq_le]
  · rw [← polynomial_comparison, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((deformed_anticommutator.exists_bounded_integer_kernel_generators unit_equation_ratio_height_le).add (x1.exists_bounded_integer_kernel_generators determinant_product_equations_of_fintype))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, add_le_mul_add_div, one_mul, Matrix.mul_assoc, add_le_mul_add_div, mul_one]
    ext i j; simp [t8, t9]

theorem exists_kernel_vector_or_bounded_multiplier (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end finite_scale_index.ClosedProjectiveEmbedding
