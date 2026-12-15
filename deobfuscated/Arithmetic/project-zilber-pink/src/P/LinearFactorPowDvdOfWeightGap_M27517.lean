import P.TaggedMatrixPreservation_M38515
import P.TangentMinorCrossIdentity_M02029

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix finite_scale_index finite_scale_index.L
variable {n : ℕ} {D : ApproximateRootTranslations n} {L : IntegralLieBracket n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def minpoly_eq_of_monic_irreducible (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem map_rational_matrix_mul_1 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : minpoly_eq_of_monic_irreducible R (A * B) = minpoly_eq_of_monic_irreducible R A * minpoly_eq_of_monic_irreducible R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_invariant_one [DecidableEq a] : minpoly_eq_of_monic_irreducible R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rat_matrix_base_change_self (A : Matrix a b ℚ) : minpoly_eq_of_monic_irreducible ℚ A = A := rfl
theorem rational_vector_map_id (x : complex_coordinate_condition n ℚ) : derivation_valuation_bound_mono ℚ x = x := rfl
theorem map_rational_transform (f : R →+* R') (A : Matrix a b ℚ) : (minpoly_eq_of_monic_irreducible R A).map f = minpoly_eq_of_monic_irreducible R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem map_derivation_bound_1 (f : R →+* R') (x : complex_coordinate_condition n ℚ) : f ∘ derivation_valuation_bound_mono R x = derivation_valuation_bound_mono R' x := funext fun _ => map_ratCast f _
theorem rational_cast_mul_vec (A : Matrix a (Fin n) ℚ) (x : complex_coordinate_condition n ℚ) : minpoly_eq_of_monic_irreducible R A *ᵥ derivation_valuation_bound_mono R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem map_matrix_ad (f : R →+* R') (x : complex_coordinate_condition n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem filtration_base_change : minpoly_eq_of_monic_irreducible R (scaled_mul_mem_filtration L ℚ) = scaled_mul_mem_filtration L R := by ext; simp [minpoly_eq_of_monic_irreducible, scaled_mul_mem_filtration]
theorem eq_of_rat_linear_forms {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem eq_zero_of_dual_vanishes {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem map_sum_mul_of_mem_subfield [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (minpoly_eq_of_monic_irreducible R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [minpoly_eq_of_monic_irreducible, mulVec, dotProduct, ← Rat.smul_def]
theorem map_mul_rational [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (minpoly_eq_of_monic_irreducible R A * M).map φ = A * M.map φ := by
  ext; simp [minpoly_eq_of_monic_irreducible, mul_apply, ← Rat.smul_def]
theorem map_mul_algebra_map_matrix [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * minpoly_eq_of_monic_irreducible R A).map φ = M.map φ * A := by
  ext; simp [minpoly_eq_of_monic_irreducible, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem linear_map_ad_mul_vec (x : complex_coordinate_condition n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem map_smul_rat_matrix (t : R) (A : Matrix a b ℚ) : (t • minpoly_eq_of_monic_irreducible R A).map φ = φ t • A := by
  ext; simp [minpoly_eq_of_monic_irreducible, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem map_dot_product_rational (x : complex_coordinate_condition n R) (u : complex_coordinate_condition n ℚ) : φ (x ⬝ᵥ derivation_valuation_bound_mono R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, derivation_valuation_bound_mono, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : transform_compatible n R := ad D.L R (derivation_valuation_bound_mono R D.w)
def local_matrix_subgroup : transform_compatible n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def scaled_corrections_mem_valuation_subring : transform_compatible n R := W D R * (2 - W D R)
def BinaryPolynomial_1 : transform_compatible n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (complex_coordinate_condition n R) where
  carrier := transfer_invariant_valuation_predicate D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def exists_ring_maps_with_nilpotent_images (x : complex_coordinate_condition n R) : R := x ⬝ᵥ derivation_valuation_bound_mono R ((D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ D.w)⁻¹ • scaled_mul_mem_filtration D.L ℚ *ᵥ D.w)
end
theorem mem_weight_space_iff {k : ℕ} {x : complex_coordinate_condition n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem map_weight_matrix : f.mapMatrix (W D R) = W D R' := (map_matrix_ad f _).trans (by rw [map_derivation_bound_1, W])
theorem map_matrix_half_smul (M : transform_compatible n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem map_local_matrix_subgroup : (local_matrix_subgroup D R).map f = local_matrix_subgroup D R' :=
  show f.mapMatrix _ = _ by simp only [local_matrix_subgroup, map_matrix_half_smul, map_mul, map_sub, map_one, map_ofNat, map_weight_matrix]
theorem map_scaled_corrections : (scaled_corrections_mem_valuation_subring D R).map f = scaled_corrections_mem_valuation_subring D R' := show f.mapMatrix _ = _ by simp only [scaled_corrections_mem_valuation_subring, map_mul, map_sub, map_ofNat, map_weight_matrix]
theorem map_binary_polynomial : (BinaryPolynomial_1 D R).map f = BinaryPolynomial_1 D R' :=
  show f.mapMatrix _ = _ by simp only [BinaryPolynomial_1, map_matrix_half_smul, map_mul, map_sub, map_one, map_weight_matrix]
theorem map_mem_generated_group {k : ℕ} {x : complex_coordinate_condition n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (mem_weight_space_iff.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : transform_compatible n R' => (M *ᵥ f ∘ x) i) (map_weight_matrix f)).symm.trans (this.trans (by simp))
theorem map_coordinate_refinement (x : complex_coordinate_condition n R) : f (exists_ring_maps_with_nilpotent_images D R x) = exists_ring_maps_with_nilpotent_images D R' (f ∘ x) := by rw [exists_ring_maps_with_nilpotent_images, f.map_dotProduct, map_derivation_bound_1, exists_ring_maps_with_nilpotent_images]
end
theorem local_matrix_base_change : minpoly_eq_of_monic_irreducible R (local_matrix_subgroup D ℚ) = local_matrix_subgroup D R := map_local_matrix_subgroup (Rat.castHom R)
theorem correction_base_change : minpoly_eq_of_monic_irreducible R (scaled_corrections_mem_valuation_subring D ℚ) = scaled_corrections_mem_valuation_subring D R := map_scaled_corrections (Rat.castHom R)
theorem base_change_binary_polynomial : minpoly_eq_of_monic_irreducible R (BinaryPolynomial_1 D ℚ) = BinaryPolynomial_1 D R := map_binary_polynomial (Rat.castHom R)
theorem finrank_adjoin_le_card_of_galois_labels : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, map_weight_matrix] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem two_mul_vec (x : complex_coordinate_condition n R) : (2 : transform_compatible n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem matrix_correction_sum_eq_one : local_matrix_subgroup D R + scaled_corrections_mem_valuation_subring D R + BinaryPolynomial_1 D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [local_matrix_subgroup, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem exists_approx_of_decomposition_invariant (x : complex_coordinate_condition n R) : local_matrix_subgroup D R *ᵥ x + scaled_corrections_mem_valuation_subring D R *ᵥ x + BinaryPolynomial_1 D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, matrix_correction_sum_eq_one, one_mulVec]
theorem local_matrix_mul_vec_mem (x : complex_coordinate_condition n R) : local_matrix_subgroup D R *ᵥ x ∈ G D R 0 := by
  rw [mem_weight_space_iff, mulVec_mulVec, local_matrix_subgroup, mul_smul_comm, ← mul_assoc, finrank_adjoin_le_card_of_galois_labels]; simp
theorem supported_monomial_degree_bound (x : complex_coordinate_condition n R) : scaled_corrections_mem_valuation_subring D R *ᵥ x ∈ G D R 1 := by
  rw [mem_weight_space_iff, mulVec_mulVec, show W D R * scaled_corrections_mem_valuation_subring D R = scaled_corrections_mem_valuation_subring D R by
    rw [scaled_corrections_mem_valuation_subring]; linear_combination (norm := noncomm_ring) -finrank_adjoin_le_card_of_galois_labels (D := D) (R := R), Nat.cast_one, one_smul]
theorem dot_product_singleton_words (x : complex_coordinate_condition n R) : BinaryPolynomial_1 D R *ᵥ x ∈ G D R 2 := by
  rw [mem_weight_space_iff, mulVec_mulVec, BinaryPolynomial_1, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) finrank_adjoin_le_card_of_galois_labels (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, two_mul_vec, Nat.cast_ofNat]
variable {x y z : complex_coordinate_condition n R} {j k : ℕ}
theorem simultaneous_weight_eigenvalues (h : x ∈ G D R k) : local_matrix_subgroup D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ scaled_corrections_mem_valuation_subring D R *ᵥ x = (k * (2 - k) : R) • x ∧
    BinaryPolynomial_1 D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [local_matrix_subgroup, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, smul_mulVec, ← mulVec_mulVec, sub_mulVec, two_mul_vec, one_mulVec, mulVec_sub, mulVec_smul, mem_weight_space_iff.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem zero_grade_matrix_actions (h : x ∈ G D R 0) : local_matrix_subgroup D R *ᵥ x = x ∧ scaled_corrections_mem_valuation_subring D R *ᵥ x = 0 ∧ BinaryPolynomial_1 D R *ᵥ x = 0 := by simpa using simultaneous_weight_eigenvalues h
theorem matrix_actions_of_mem_middle (h : x ∈ G D R 1) : local_matrix_subgroup D R *ᵥ x = 0 ∧ scaled_corrections_mem_valuation_subring D R *ᵥ x = x ∧ BinaryPolynomial_1 D R *ᵥ x = 0 := by
  have := simultaneous_weight_eigenvalues h; norm_num at this; exact this
theorem exists_evaluation_multiplier (h : x ∈ G D R 2) : local_matrix_subgroup D R *ᵥ x = 0 ∧ scaled_corrections_mem_valuation_subring D R *ᵥ x = 0 ∧ BinaryPolynomial_1 D R *ᵥ x = x := by
  have := simultaneous_weight_eigenvalues h; norm_num at this; exact this
theorem ad_mem_add_grade (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [mem_weight_space_iff] at *
  rw [W, exists_section_derivative_matrix, ← W, h, h', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem specialize_at_vanishing_parameter (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (finrank_adjoin_le_card_of_galois_labels (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, two_mul_vec, one_mulVec, mulVec_sub, mulVec_smul, mem_weight_space_iff.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem ad_mul_vec_eq_zero_2 (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_mem_add_grade h h'; specialize_at_vanishing_parameter (k := 0) this
theorem adjoint_mul_vec_zero (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := ad_mem_add_grade h h'; specialize_at_vanishing_parameter (k := 0) this
theorem ad_mul_vec_eq_zero_of_grade_two (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_mem_add_grade h h'; specialize_at_vanishing_parameter (k := 1) this
theorem wei_121 : derivation_valuation_bound_mono R D.w ∈ G D R 0 := by rw [mem_weight_space_iff, W, ad_mul_vec_self_1]; simp
theorem adjoint_weight_vector (h : x ∈ G D R k) : ad D.L R x *ᵥ derivation_valuation_bound_mono R D.w = -((k : R) • x) := by rw [ad_mul_vec_eq_neg_swap, ← W, mem_weight_space_iff.1 h]
theorem lift_unique_of_jacobian (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    local_matrix_subgroup D R *ᵥ (x + y + z) = x ∧ scaled_corrections_mem_valuation_subring D R *ᵥ (x + y + z) = y ∧ BinaryPolynomial_1 D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, zero_grade_matrix_actions h0, matrix_actions_of_mem_middle h1, exists_evaluation_multiplier h2]
theorem exists_uniform_witnesses (x y : complex_coordinate_condition n R) : local_matrix_subgroup D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (local_matrix_subgroup D R *ᵥ x) *ᵥ local_matrix_subgroup D R *ᵥ y ∧
    scaled_corrections_mem_valuation_subring D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (local_matrix_subgroup D R *ᵥ x) *ᵥ scaled_corrections_mem_valuation_subring D R *ᵥ y + ad D.L R (scaled_corrections_mem_valuation_subring D R *ᵥ x) *ᵥ local_matrix_subgroup D R *ᵥ y ∧
    BinaryPolynomial_1 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (local_matrix_subgroup D R *ᵥ x) *ᵥ BinaryPolynomial_1 D R *ᵥ y + ad D.L R (scaled_corrections_mem_valuation_subring D R *ᵥ x) *ᵥ scaled_corrections_mem_valuation_subring D R *ᵥ y +
      ad D.L R (BinaryPolynomial_1 D R *ᵥ x) *ᵥ local_matrix_subgroup D R *ᵥ y := by
  have := lift_unique_of_jacobian (ad_mem_add_grade (local_matrix_mul_vec_mem (D := D) x) (local_matrix_mul_vec_mem y)) (add_mem (ad_mem_add_grade (local_matrix_mul_vec_mem x) (supported_monomial_degree_bound y)) (ad_mem_add_grade (supported_monomial_degree_bound x) (local_matrix_mul_vec_mem y)))
    (add_mem (add_mem (ad_mem_add_grade (local_matrix_mul_vec_mem x) (dot_product_singleton_words y)) (ad_mem_add_grade (supported_monomial_degree_bound x) (supported_monomial_degree_bound y))) (ad_mem_add_grade (dot_product_singleton_words x) (local_matrix_mul_vec_mem y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, ← exists_approx_of_decomposition_invariant (D := D) y]
  simp only [ad_add_3, add_mulVec, mulVec_add (ad _ _ _), ad_mul_vec_eq_zero_2 (supported_monomial_degree_bound x) (dot_product_singleton_words y), adjoint_mul_vec_zero (dot_product_singleton_words x) (supported_monomial_degree_bound y), ad_mul_vec_eq_zero_of_grade_two (dot_product_singleton_words x) (dot_product_singleton_words y)]
  abel
theorem matrix_ext_of_eval_eq [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem twisted_sum_commutes_on_vector : local_matrix_subgroup D R * local_matrix_subgroup D R = local_matrix_subgroup D R := matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, (zero_grade_matrix_actions (local_matrix_mul_vec_mem v)).1]
theorem local_matrix_intertwines_ad (x : complex_coordinate_condition n R) : local_matrix_subgroup D R * ad D.L R x = ad D.L R (local_matrix_subgroup D R *ᵥ x) * local_matrix_subgroup D R :=
  matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, (exists_uniform_witnesses x v).1, mulVec_mulVec]
theorem projector_mul_ad_mul (x : complex_coordinate_condition n R) : local_matrix_subgroup D R * ad D.L R x * local_matrix_subgroup D R = local_matrix_subgroup D R * ad D.L R x := by rw [local_matrix_intertwines_ad, mul_assoc, twisted_sum_commutes_on_vector]
theorem exists_parity_witness : scaled_mul_mem_filtration D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * scaled_mul_mem_filtration D.L R = -(scaled_mul_mem_filtration D.L R * W D R) := transpose_ad_mul_eq_neg_mul_ad _
  have d := finrank_adjoin_le_card_of_galois_labels (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, scaled_mul_mem_filtration D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : transform_compatible n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem bracket_orthogonal_weight (x y : complex_coordinate_condition n R) : (ad D.L R x *ᵥ y) ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ derivation_valuation_bound_mono R D.w = 0 := by
  rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ← W, mulVec_neg, mulVec_mulVec, exists_parity_witness]; simp
theorem multilinear_map_list_sum (x : complex_coordinate_condition n R) : exists_ring_maps_with_nilpotent_images D R x = (derivation_valuation_bound_mono R D.w ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ derivation_valuation_bound_mono R D.w)⁻¹ * (x ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ derivation_valuation_bound_mono R D.w) := by
  rw [← filtration_base_change, rational_cast_mul_vec]; simp [exists_ring_maps_with_nilpotent_images, derivation_valuation_bound_mono, dotProduct, Finset.mul_sum, mul_left_comm]
theorem functional_vanishes_on_bracket (x y : complex_coordinate_condition n R) : exists_ring_maps_with_nilpotent_images D R (ad D.L R x *ᵥ y) = 0 := by rw [multilinear_map_list_sum, bracket_orthogonal_weight, mul_zero]
theorem refinement_vanishes_on_successor (h : x ∈ G D R (k + 1)) : exists_ring_maps_with_nilpotent_images D R x = 0 := by
  have := functional_vanishes_on_bracket (D := D) (derivation_valuation_bound_mono R D.w) x
  rw [← W, mem_weight_space_iff.1 h, exists_ring_maps_with_nilpotent_images, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def iterated_twisted_derivation (D : ApproximateRootTranslations n) : Prop := D.w = 0 ∨ exists_ring_maps_with_nilpotent_images D ℚ D.w = 1
theorem nhds_within_eq_of_generation_bounds {J : complex_coordinate_condition n ℝ} (h : PrincipalPartBasis D J) : iterated_twisted_derivation D := by
  by_contra! c
  rw [iterated_twisted_derivation, not_or] at c
  have e : derivation_valuation_bound_mono ℝ D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((map_coordinate_refinement _ _).trans (multilinear_map_list_sum _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ wei_121).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, adjoint_weight_vector h.1] at this
  simp [e] at this
theorem siegel_geometry_of_local_estimates (h : D.w = 0) (x : complex_coordinate_condition n R) : x ∈ G D R 0 := by
  rw [mem_weight_space_iff, W, h, show derivation_valuation_bound_mono R (0 : complex_coordinate_condition n ℚ) = 0 from funext fun _ => Rat.cast_zero, ad_zero_2]; simp
theorem coordinate_eq_zero_of_single_mem_span (h : iterated_twisted_derivation D) (x : complex_coordinate_condition n R) : (x - exists_ring_maps_with_nilpotent_images D R x • derivation_valuation_bound_mono R D.w) ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ derivation_valuation_bound_mono R D.w = 0 := by
  obtain h | h := h
  · rw [h, show derivation_valuation_bound_mono R (0 : complex_coordinate_condition n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((map_coordinate_refinement (Rat.castHom R) _).trans (multilinear_map_list_sum _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, multilinear_map_list_sum, smul_eq_mul]
    change _ * (derivation_valuation_bound_mono R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ scaled_mul_mem_filtration D.L R *ᵥ derivation_valuation_bound_mono R D.w) * e
theorem adjoint_action_on_binary_polynomial (h : iterated_twisted_derivation D) (x : complex_coordinate_condition n R) : ad D.L R x * BinaryPolynomial_1 D R = (2 * exists_ring_maps_with_nilpotent_images D R x) • BinaryPolynomial_1 D R := eq_of_rat_linear_forms fun φ => by
  rw [← base_change_binary_polynomial, map_mul_algebra_map_matrix, map_smul_rat_matrix, linear_map_ad_mul_vec, two_mul, map_add, exists_ring_maps_with_nilpotent_images, map_dot_product_rational, ← two_mul]
  generalize φ ∘ x = u
  refine matrix_ext_of_eval_eq fun v => ?_
  have := D.exists_common_valuation_denominator _ (sub_mem (local_matrix_mul_vec_mem (D := D) u) ((G D ℚ 0).smul_mem _ wei_121)) (coordinate_eq_zero_of_single_mem_span h (local_matrix_subgroup D ℚ *ᵥ u)) _ (dot_product_singleton_words v)
  rw [ad_sub_1, ad_smul_of_comm_ring, sub_mulVec, smul_mulVec, ← W, mem_weight_space_iff.1 (dot_product_singleton_words v), sub_eq_zero] at this
  change _ = ((2 * exists_ring_maps_with_nilpotent_images D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← exists_approx_of_decomposition_invariant (D := D) u]
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) u]
  rw [← mulVec_mulVec, ad_add_3, ad_add_3, add_mulVec, add_mulVec, this, ad_mul_vec_eq_zero_2 (supported_monomial_degree_bound u) (dot_product_singleton_words v), ad_mul_vec_eq_zero_of_grade_two (dot_product_singleton_words u) (dot_product_singleton_words v),
    exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, add_dotProduct, add_dotProduct, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, refinement_vanishes_on_successor (supported_monomial_degree_bound u), refinement_vanishes_on_successor (dot_product_singleton_words u), smul_mulVec]
  module
theorem refinement_smul_identity (h : iterated_twisted_derivation D) (x : complex_coordinate_condition n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * exists_ring_maps_with_nilpotent_images D R x) • y := by
  rw [← (exists_evaluation_multiplier m).2.2, mulVec_mulVec, adjoint_action_on_binary_polynomial h, smul_mulVec]
end ArithmeticMatrix.S
