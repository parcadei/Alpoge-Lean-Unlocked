import P.MemOfCoordinateExtension_M09191

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix finite_scale_index finite_scale_index.L
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation PlaceSpecialization)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound is_projective_tensor_power IteratedIdealBounds block_coordinate_linearity_and_recovery)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def ZeroFreePolydisc (χ : complex_coordinate_condition n ℚ) : transform_compatible n R := -((scaled_corrections_mem_valuation_subring D R)ᵀ * (of fun a => derivation_valuation_bound_mono R χ ᵥ* (D.L.c a).map Int.cast) * scaled_corrections_mem_valuation_subring D R)
theorem base_change_zero_free_polydisc (χ : complex_coordinate_condition n ℚ) : minpoly_eq_of_monic_irreducible R (ZeroFreePolydisc D ℚ χ) = ZeroFreePolydisc D R χ := by
  rw [ZeroFreePolydisc, ZeroFreePolydisc, ← correction_base_change (R := R)]; ext; simp [minpoly_eq_of_monic_irreducible, mul_apply, vecMul, dotProduct, derivation_valuation_bound_mono]
theorem dot_matrix_eq_neg_adjoint_pairing (χ : complex_coordinate_condition n ℚ) (u v : complex_coordinate_condition n R) : u ⬝ᵥ ZeroFreePolydisc D R χ *ᵥ v = -(derivation_valuation_bound_mono R χ ⬝ᵥ ad D.L R (scaled_corrections_mem_valuation_subring D R *ᵥ u) *ᵥ scaled_corrections_mem_valuation_subring D R *ᵥ v) := by
  rw [ZeroFreePolydisc, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem map_symplectic_matrix_1 (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem map_symplectic_matrix_entry (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (map_symplectic_matrix_1 f) i) j
theorem map_block_construction_1 (f : R →+* R') (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : IteratedIdealBounds r R) :
    (bounded_aeval_of_common_denominator c a v S).map f = bounded_aeval_of_common_denominator (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j <;>
    simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, map_symplectic_matrix_entry, mul_apply, one_apply, apply_ite f]
theorem bilinear_map_base_change (f : R →+* R') (p q : is_projective_tensor_power g r R) : (bilinear_operation_bound p q).map f = bilinear_operation_bound (p.map f) (q.map f) := by
  ext; simp [bilinear_operation_bound, map_symplectic_matrix_entry, mul_apply]
theorem exists_primitive_root_decomposition (x : complex_coordinate_condition n R) : exists_ring_maps_with_nilpotent_images D R (local_matrix_subgroup D R *ᵥ x) = exists_ring_maps_with_nilpotent_images D R x := by
  conv_rhs => rw [← exists_approx_of_decomposition_invariant (D := D) x, exists_ring_maps_with_nilpotent_images, add_dotProduct, add_dotProduct, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, ← exists_ring_maps_with_nilpotent_images, refinement_vanishes_on_successor (supported_monomial_degree_bound x), refinement_vanishes_on_successor (dot_product_singleton_words x), add_zero, add_zero]

structure OrthogonalMatrixSplitting (D : ApproximateRootTranslations n) (g r : ℕ) where
  χ : Fin r → complex_coordinate_condition n ℚ
  E : Fin r → Matrix (power_series_order_ideal g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ
  one : ∑ j, E j * F j = 1
  gradient_eq_fderiv_sum : ∀ i j, F i * E j = if i = j then scaled_corrections_mem_valuation_subring D ℚ else 0
  exists_valuation_comparison_family : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then ZeroFreePolydisc D ℚ (χ j) else 0
theorem exists_orthogonal_splitting_with_character {J₀ : complex_coordinate_condition n ℝ} (h : PrincipalPartBasis D J₀) (χ : Fin r → complex_coordinate_condition n ℚ) (p : ∀ j, GeneratedDegreeBound D J₀ (derivation_valuation_bound_mono ℝ (χ j))) :
    ∃ g, ∃ k : OrthogonalMatrixSplitting D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → complex_coordinate_condition n ℚ) →ₗ[ℚ] (Fin r → complex_coordinate_condition n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ ZeroFreePolydisc D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (ZeroFreePolydisc D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (scaled_corrections_mem_valuation_subring D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, supported_monomial_degree_bound]
  obtain ⟨g, b, evr_100, blm_100, def_100⟩ := normalized_vector_mem_succ B (fun u v => by
      simp only [hB, dot_matrix_eq_neg_adjoint_pairing, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_mul_vec_eq_neg_swap, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : ZeroFreePolydisc D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (ZeroFreePolydisc D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1] at this
        rwa [dot_matrix_eq_neg_adjoint_pairing])
      have m' : derivation_valuation_bound_mono ℝ (v j) ∈ G D ℝ 1 := map_mem_generated_group (Rat.castHom ℝ) (m j trivial)
      have := dot_matrix_eq_neg_adjoint_pairing (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ derivation_valuation_bound_mono ℝ (v j)) (derivation_valuation_bound_mono ℝ (v j))
      rw [← base_change_zero_free_polydisc, rational_cast_mul_vec, e, (matrix_actions_of_mem_middle m').2.1, (matrix_actions_of_mem_middle (ad_mem_add_grade (j := 0) h.1 m')).2.1, ad_mul_vec_eq_neg_swap (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ : ∃ F : Fin r → Matrix (Fin n) (power_series_order_ideal g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ ZeroFreePolydisc D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (ZeroFreePolydisc D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (evr_100 i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← blm_100, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, ZeroFreePolydisc D ℚ (χ j) * scaled_corrections_mem_valuation_subring D ℚ = ZeroFreePolydisc D ℚ (χ j) ∧ (scaled_corrections_mem_valuation_subring D ℚ)ᵀ * ZeroFreePolydisc D ℚ (χ j) = ZeroFreePolydisc D ℚ (χ j) := fun j =>
    ⟨exists_endomorphism_of_transcendence_basis fun u v => by rw [← mulVec_mulVec, dot_matrix_eq_neg_adjoint_pairing, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1], exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_matrix_eq_neg_adjoint_pairing, dot_matrix_eq_neg_adjoint_pairing, (matrix_actions_of_mem_middle (supported_monomial_degree_bound _)).2.1]⟩
  have sec_103 : ∀ M : Matrix (power_series_order_ideal g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have gradient_eq_fderiv_sum : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j))) = if i = j then scaled_corrections_mem_valuation_subring D ℚ else 0 := fun i j => matrix_ext_of_eval_eq fun v => by
    have := congrFun (def_100 ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j))) *ᵥ v) - Pi.single j (scaled_corrections_mem_valuation_subring D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => complex_coordinate_condition n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, map_ring_bifiltration_exp_mul_exp, mulVec_mulVec, sec_103, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * ZeroFreePolydisc D ℚ (χ j)), F, ?_, gradient_eq_fderiv_sum, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, map_ring_bifiltration_exp_mul_exp, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, sec_103, ← Matrix.mul_assoc, ← transpose_mul, gradient_eq_fderiv_sum]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace OrthogonalMatrixSplitting
variable (k : OrthogonalMatrixSplitting D g r) {x y : complex_coordinate_condition n R} {i j : Fin r}
theorem is_unit_of_specialized_block_matrix (u : power_series_order_ideal g → R) : ∑ j, minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ minpoly_eq_of_monic_irreducible R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← map_rational_matrix_mul_1]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem matrix_unit_mul_vec (x : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R (k.F i) *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ x = if i = j then scaled_corrections_mem_valuation_subring D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← map_rational_matrix_mul_1, k.gradient_eq_fderiv_sum]
  split_ifs
  exacts [by rw [correction_base_change], by simp [minpoly_eq_of_monic_irreducible]]
theorem symplectic_embedding_pairing (x y : complex_coordinate_condition n R) : (minpoly_eq_of_monic_irreducible R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ y =
    if i = j then -(derivation_valuation_bound_mono R (k.χ j) ⬝ᵥ ad D.L R (scaled_corrections_mem_valuation_subring D R *ᵥ x) *ᵥ scaled_corrections_mem_valuation_subring D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_symplectic_matrix_1 (Rat.castHom R)]
  change x ⬝ᵥ (minpoly_eq_of_monic_irreducible R (k.E i)ᵀ * minpoly_eq_of_monic_irreducible R _ * _) *ᵥ y = _
  rw [← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1, k.exists_valuation_comparison_family]
  split_ifs
  exacts [by rw [base_change_zero_free_polydisc, dot_matrix_eq_neg_adjoint_pairing], by simp [minpoly_eq_of_monic_irreducible]]
theorem component_mul_projection_apply (x : complex_coordinate_condition n R) : minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ scaled_corrections_mem_valuation_subring D R *ᵥ x = minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ x := by
  rw [← k.is_unit_of_specialized_block_matrix (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.matrix_unit_mul_vec, e, -mulVec_mulVec]) (by simp), k.matrix_unit_mul_vec, ite_eq_left rfl]
theorem graded_generator_bound (u : power_series_order_ideal g → R) : minpoly_eq_of_monic_irreducible R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.is_unit_of_specialized_block_matrix u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.matrix_unit_mul_vec]; split_ifs; exacts [supported_monomial_degree_bound _, zero_mem _]
theorem ext1 {M N : upper_half_plane_relation g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ v = N *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ v) : M = N := matrix_ext_of_eval_eq fun u => by
  rw [← k.is_unit_of_specialized_block_matrix u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.graded_generator_bound u)
section
variable (R)
def a : complex_coordinate_condition n R →ₗ[R] upper_half_plane_relation g R where
  toFun x := ∑ j, minpoly_eq_of_monic_irreducible R (k.E j) * ad D.L R x * minpoly_eq_of_monic_irreducible R (k.F j) - exists_ring_maps_with_nilpotent_images D R x • 1
  map_add' x y := by simp only [ad_add_3, exists_ring_maps_with_nilpotent_images, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [ad_smul_of_comm_ring, exists_ring_maps_with_nilpotent_images, smul_sub, Finset.smul_sum, mul_smul]
def v : complex_coordinate_condition n R →ₗ[R] is_projective_tensor_power g r R where
  toFun x := of fun i j => (minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : complex_coordinate_condition n R →ₗ[R] IteratedIdealBounds r R where
  toFun x := diagonal fun j => 2 * derivation_valuation_bound_mono R (k.χ j) ⬝ᵥ BinaryPolynomial_1 D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : complex_coordinate_condition n R) : upper_half_plane_relation (g + r) R := bounded_aeval_of_common_denominator (-exists_ring_maps_with_nilpotent_images D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem polynomial_expression_bound_map_of_monomials (M : block_coordinate_linearity_and_recovery) (x y : complex_coordinate_condition n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, exists_ring_maps_with_nilpotent_images, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : block_coordinate_linearity_and_recovery) : complex_coordinate_condition n R →ₗ[R] upper_half_plane_relation (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.polynomial_expression_bound_map_of_monomials M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.polynomial_expression_bound_map_of_monomials M 0 0 (1 : R)] using k.polynomial_expression_bound_map_of_monomials M 0 x c
theorem adjoint_intertwining_eq (x : complex_coordinate_condition n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ y = minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ ad D.L R (local_matrix_subgroup D R *ᵥ x) *ᵥ y - exists_ring_maps_with_nilpotent_images D R x • minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ y := by
  change (_ - _ : upper_half_plane_relation g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.matrix_unit_mul_vec, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.matrix_unit_mul_vec, ite_eq_left rfl, ← mulVec_mulVec,
    (matrix_actions_of_mem_middle h).2.1, ← k.component_mul_projection_apply, (exists_uniform_witnesses x y).2.1, (matrix_actions_of_mem_middle h).1, (matrix_actions_of_mem_middle h).2.1, mulVec_zero, add_zero]
theorem exists_polynomial_circuit_coefficients (x : complex_coordinate_condition n R) : k.a R (local_matrix_subgroup D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.adjoint_intertwining_eq _ h, k.adjoint_intertwining_eq _ h, exists_primitive_root_decomposition, (zero_grade_matrix_actions (local_matrix_mul_vec_mem x)).1]
theorem valuation_bound_of_derivation_basis (x : complex_coordinate_condition n R) : k.v R (scaled_corrections_mem_valuation_subring D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.component_mul_projection_apply x) i
theorem valuation_le_of_power_ratio_mem (x : complex_coordinate_condition n R) : k.s R (BinaryPolynomial_1 D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(exists_evaluation_multiplier (dot_product_singleton_words x)).2.2])
theorem place_specialization_apply (w : iterated_twisted_derivation D) (x : complex_coordinate_condition n R) : PlaceSpecialization (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.is_unit_of_specialized_block_matrix u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.graded_generator_bound (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.adjoint_intertwining_eq _ h,
    k.adjoint_intertwining_eq _ m]
  have := congrArg (derivation_valuation_bound_mono R (k.χ j) ⬝ᵥ ·) ((exists_section_derivative_matrix _ _ _).symm.trans (refinement_smul_identity w (local_matrix_subgroup D R *ᵥ x) (ad_mem_add_grade m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.symplectic_embedding_pairing, exists_primitive_root_decomposition,
    (matrix_actions_of_mem_middle h).2.1, (matrix_actions_of_mem_middle m).2.1, (matrix_actions_of_mem_middle (ad_mem_add_grade (local_matrix_mul_vec_mem x) h)).2.1, (matrix_actions_of_mem_middle (ad_mem_add_grade (local_matrix_mul_vec_mem x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem matrix_component_bracket (x y : complex_coordinate_condition n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.adjoint_intertwining_eq _ h, mulVec_sub, mulVec_smul, k.adjoint_intertwining_eq _ (ad_mem_add_grade (local_matrix_mul_vec_mem _) h), functional_vanishes_on_bracket, (exists_uniform_witnesses x y).1, ad_mul_vec_eq_commutator]
  module
theorem vector_component_bracket (x y : complex_coordinate_condition n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -exists_ring_maps_with_nilpotent_images D R y • k.v R x - -exists_ring_maps_with_nilpotent_images D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ y - k.a R y *ᵥ minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ x + -exists_ring_maps_with_nilpotent_images D R y • minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ x -
        -exists_ring_maps_with_nilpotent_images D R x • minpoly_eq_of_monic_irreducible R (k.E j) *ᵥ y by
    rw [← k.component_mul_projection_apply, ← k.component_mul_projection_apply x, ← k.component_mul_projection_apply y, k.adjoint_intertwining_eq _ (supported_monomial_degree_bound _), k.adjoint_intertwining_eq _ (supported_monomial_degree_bound _), (exists_uniform_witnesses x y).2.1, ad_mul_vec_eq_neg_swap (scaled_corrections_mem_valuation_subring D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem central_component_lie_bracket (w : iterated_twisted_derivation D) (x y : complex_coordinate_condition n R) : k.s R (ad D.L R x *ᵥ y) =
    bilinear_operation_bound (k.v R x) (k.v R y) + (2 * -exists_ring_maps_with_nilpotent_images D R y) • k.s R x - (2 * -exists_ring_maps_with_nilpotent_images D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.symplectic_embedding_pairing x y)
  simp only [bilinear_operation_bound, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (exists_uniform_witnesses x y).2.2, ad_mul_vec_eq_neg_swap (BinaryPolynomial_1 D R *ᵥ x), ad_mul_vec_eq_neg_swap (scaled_corrections_mem_valuation_subring D R *ᵥ y), refinement_smul_identity w _ (dot_product_singleton_words _), exists_primitive_root_decomposition, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem representation_ad_eq_commutator_1 (M : block_coordinate_linearity_and_recovery) (w : iterated_twisted_derivation D) (x y : complex_coordinate_condition n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.place_specialization_apply w x) (k.place_specialization_apply w y)).symm
  rw [← k.matrix_component_bracket, ← k.vector_component_bracket, ← k.central_component_lie_bracket w, ← neg_zero, ← functional_vanishes_on_bracket (D := D) x y]; rfl
variable (f : R →+* R')
theorem product_field_automorphism_map_1 (x : complex_coordinate_condition n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← map_coordinate_refinement]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← map_rational_transform f, ← map_rational_transform f, ← map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem map_vector_component (x : complex_coordinate_condition n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [map_rational_transform]; rfl)
theorem map_coordinate_matrix (x : complex_coordinate_condition n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, map_derivation_bound_1, ← map_binary_polynomial f, ← funext (f.map_mulVec _ x)]; rfl))
theorem sum_smul_basis_eq_representation (M : block_coordinate_linearity_and_recovery) (x : complex_coordinate_condition n R) : ∑ i, x i • minpoly_eq_of_monic_irreducible R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((map_block_construction_1 (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, map_coordinate_refinement, product_field_automorphism_map_1, map_vector_component, map_coordinate_matrix]; rfl))
end OrthogonalMatrixSplitting
end ArithmeticMatrix.S
