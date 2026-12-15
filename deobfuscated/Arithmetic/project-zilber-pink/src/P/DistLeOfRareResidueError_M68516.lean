import P.ExistsFixedTripotentOfIdempotent_M72723
import P.DifferentialHeightData_M07810

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.OrthogonalIdempotentDecomposition
open Matrix Complex finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding Polynomial Submodule
open Lie (exists_integral_commutator_expansion)
open scoped ComplexOrder
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {T U V A B : RootCorootAxioms D.n} {v : complex_coordinate_condition D.n ℚ}

theorem real_cast_bilinear_form (u v : complex_coordinate_condition D.n ℚ) : cartier_operator_of_perfect_field u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field v = ((u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, dotProduct, mulVec]
theorem orthogonal_on_residue_set {u : complex_coordinate_condition D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field v = 0) : ∀ w ∈ derivation_residue_set V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w = 0 :=
  (mul_vec_mem_of_generators (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin))).2 o
theorem faithful_killing_representation (h : D.lie_subspace_compatible V y) {u : complex_coordinate_condition D.n ℝ} (m : u ∈ derivation_residue_set V) (o : ∀ v ∈ V, u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field v = 0) : u = 0 :=
  by_contra fun n => (quadratic_form_neg_on_centralizer h.1 n).ne (orthogonal_on_residue_set o _ (affine_map_preserves_subspace h u m))
theorem eq_zero_of_trace_orthogonal (h : D.lie_subspace_compatible V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (faithful_killing_representation h (rational_cast_mem_real_span m) fun w b => by rw [real_cast_bilinear_form, o w b, Rat.cast_zero]) i)
theorem ske_100 (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (scaled_mul_mem_filtration D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem trace_span_of_paired_scalars (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.subobject_of_weighted_submodule y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : RootCorootAxioms D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ derivation_residue_set U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, mem_real_span_of_rational_duals.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem exists_base_coordinates_of_galois_stable_line (h : ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field v = 0) : v ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := mem_matrix_centralizer_iff.2 fun x m =>
  trace_span_of_paired_scalars (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (linear_map_ad_mul_vec φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem eval_eq_zero_of_mapped_theta_vanishing (h : D.lie_subspace_compatible V y) : ∀ x ∈ D.subobject_of_weighted_submodule y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  trace_span_of_paired_scalars le_rfl fun φ v c => linear_map_ad_mul_vec φ y v ▸ mem_real_span_of_rational_duals.1 (h.2.2 v c) φ
theorem ad_mem_of_lie_compatible (h : D.lie_subspace_compatible V y) : ∀ x ∈ D.subobject_of_weighted_submodule y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (eval_eq_zero_of_mapped_theta_vanishing h x a v c)
theorem exists_spanning_field_generators (hy : y ∈ D.X) (l : V ≤ D.subobject_of_weighted_submodule y) (h : ∀ x ∈ D.subobject_of_weighted_submodule y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.lie_subspace_compatible V y :=
  ⟨hy, fun x a => h x (l a), fun v c => mem_real_span_of_rational_duals.2 fun φ => by
    rw [linear_map_ad_mul_vec]; exact h _ (mem_real_span_of_rational_duals.1 (small_range_sequence_of_det hy).2.2 φ) v c⟩
theorem ad_mem_derived_subspace {x : complex_coordinate_condition D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.aev_100 V := subset_span ⟨x, a, v, b, rfl⟩
theorem derived_span_le_of_brackets_mem (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.aev_100 V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem mollify_support_and_fderiv (hy : y ∈ D.X) : D.aev_100 (D.subobject_of_weighted_submodule y) ≤ D.subobject_of_weighted_submodule y := derived_span_le_of_brackets_mem (small_range_sequence_of_det hy).2.1
theorem lie_compatible_subobject (hy : y ∈ D.X) : D.lie_subspace_compatible (D.aev_100 (D.subobject_of_weighted_submodule y)) y := exists_spanning_field_generators hy (mollify_support_and_fderiv hy) fun _ a _ c => ad_mem_derived_subspace a (mollify_support_and_fderiv hy c)
theorem vanishing_of_subobject_orthogonality (hy : y ∈ D.X) (a : v ∈ D.aev_100 (D.subobject_of_weighted_submodule y)) (c : v ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y)) : v = 0 :=
  eq_zero_of_trace_orthogonal (lie_compatible_subobject hy) a (derived_span_le_of_brackets_mem (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (scaled_mul_mem_filtration D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← ad_skew_adjoint, mem_matrix_centralizer_iff.1 c x m, zero_dotProduct])
theorem lie_compatible_inf (t : D.lie_subspace_compatible T y) (l : T ≤ D.subobject_of_weighted_submodule y) (h : D.lie_subspace_compatible V y) : D.lie_subspace_compatible (T ⊓ D.exists_common_valuation_denominator V) y :=
  exists_spanning_field_generators h.1 (inf_le_left.trans l) fun x a v c => ⟨eval_eq_zero_of_mapped_theta_vanishing t x a v c.1, mem_matrix_centralizer_iff.2 fun u b => by
    rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 c.2 u b, mem_matrix_centralizer_iff.1 c.2 _ (ad_mem_of_lie_compatible h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.lie_subspace_compatible T y) (l : T ≤ D.subobject_of_weighted_submodule y) (h : D.lie_subspace_compatible V y) (w : D.aev_100 V ≤ A) (w' : A ≤ T) : T ⊓ D.exists_common_valuation_denominator V ⊔ A = T :=
  ske_100 (sup_le inf_le_left w') fun v m o => eq_zero_of_trace_orthogonal (lie_compatible_inf t l h) ⟨m, mem_matrix_centralizer_iff.2 fun u a => eq_zero_of_trace_orthogonal h (ad_mem_of_lie_compatible h v (l m) u a) fun z b => by
    rw [ad_skew_adjoint, o _ (mem_sup_right (w (ad_mem_derived_subspace a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem dist_le_of_rare_residue_error (hy : y ∈ D.X) : adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) = D.subobject_of_weighted_submodule y :=
  split (lie_compatible_of_small_range (small_range_sequence_of_det hy)) le_rfl (lie_compatible_of_small_range (small_range_sequence_of_det hy)) le_rfl (mollify_support_and_fderiv hy)
theorem eq_zero_of_mem_kernel (h : D.lie_subspace_compatible V y) (l : V ≤ D.aev_100 (D.subobject_of_weighted_submodule y)) : D.ultrafilter_bounded V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (ske_100 inf_le_left fun v m o => vanishing_of_subobject_orthogonality h.1 (l m) (exists_base_coordinates_of_galois_stable_line (faithful_killing_representation h (h.2.2 v m) fun w b => by
    rw [ad_skew_adjoint, orthogonal_on_residue_set (V := V ⊓ U') (fun z c => by rw [real_cast_bilinear_form, o z c, Rat.cast_zero]) _
      (derivation_residue_inf.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem geometric_reduction_of_scalar_tower (h : D.lie_subspace_compatible V y) (l : V ≤ D.aev_100 (D.subobject_of_weighted_submodule y)) (a : v ∈ V) (c : v ∈ D.exists_common_valuation_denominator V) : v = 0 :=
  vanishing_of_subobject_orthogonality h.1 (l a) (mem_matrix_centralizer_iff.2 fun x m => eq_zero_of_trace_orthogonal h (eval_eq_zero_of_mapped_theta_vanishing h x m v a) fun u b => by
    rw [ad_mul_vec_eq_neg_swap, neg_dotProduct, ad_skew_adjoint, ad_mul_vec_eq_neg_swap v, mem_matrix_centralizer_iff.1 c u b]; simp)

theorem smooth_bilinear_compact_bound {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z)) = 0) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral A, ∀ z ∈ exists_uniform_bound_of_small_sq_integral B, Φ x z = 0 := fun _ a z b =>
  linear_map_mem_of_span (W := LinearMap.ker (Φ.flip z)) (fun x a => linear_map_mem_of_span (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem complexify_ad_mul_vec (x z : complex_coordinate_condition D.n ℚ) : ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field z) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad D.L ℚ x *ᵥ z)) := by
  rw [← real_ad_rat, complexify_ad_mul_vec_1]; rfl
theorem annihilate_creation_prod_of_vanish {n : ℕ} : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (0 : complex_coordinate_condition n ℚ)) = 0 := funext fun _ => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]
theorem adjoint_commutator_estimate (h : B ≤ D.exists_common_valuation_denominator A) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral A, ∀ z ∈ exists_uniform_bound_of_small_sq_integral B, ad D.L ℂ x *ᵥ z = 0 :=
  smooth_bilinear_compact_bound (toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L ℂ) fun x a z b => (complexify_ad_mul_vec x z).trans (by rw [mem_matrix_centralizer_iff.1 (h b) x a, annihilate_creation_prod_of_vanish])
theorem exists_intermediate_field_with_indep_generators (W : WeightedIrreducibilityBounds D.n ℂ) : ∃ U : RootCorootAxioms D.n, ∀ x, x ∈ U ↔ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complex_coordinates_of_rat]; rfl⟩
theorem smooth_mollifier_commutator_deriv_bound (m : v ∈ U) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) ∈ exists_uniform_bound_of_small_sq_integral U := block_mem_of_residue.2 (rational_cast_mem_real_span m)
theorem coordinate_sq_le_inv_diag {x : complex_coordinate_condition D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  linear_map_mem_of_span (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, annihilate_creation_prod_of_vanish]; rfl) (mem_cell_iff_scaled_bounds.2 h)

theorem norm_pairing_le_of_orthogonal {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : IntegralMatrixRealization c X := by
  unfold IntegralMatrixRealization
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := aeval_pow_eq_zero_of_eigenvalue_roots (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at shifted_commutator_sandwich_eq_zero
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast shifted_commutator_sandwich_eq_zero))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem factorial_scaled_ad_integral_realization (hy : y ∈ D.X) {a b : complex_coordinate_condition D.n ℝ} (map_tensor_action_1 : a ∈ derivation_residue_set (adjoint_conjugate_bracket_coordinates y)) (combine_algebra_blocks : b ∈ derivation_residue_set (D.aev_100 (D.subobject_of_weighted_submodule y))) (e : a + b = y) :
    IntegralMatrixRealization (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • block_mem_lie_algebra_iff a)) := by
  have multiindex_coefficient := (small_range_sequence_of_det hy).2.2
  refine norm_pairing_le_of_orthogonal (H := complexify_matrix_1 (D.exists_exponential_summability y)) (pos_def_complexification (pt_mem_of_mem_chart hy).2) ?_ fun t v n h => ?_
  · have := transpose_ad_mul_twisted_form hy a
    rw [affine_action_eq_add_double_ad, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_set_le_iff.2 inf_le_right map_tensor_action_1) y multiindex_coefficient, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg complexify_matrix_1 this
    rw [map_mul, map_neg, map_mul, ← complexify_conj_transpose, show complexify_matrix_1 (ad D.L ℝ a) = ad D.L ℂ (block_mem_lie_algebra_iff a) from (ad_complexification a).symm] at this
    generalize complexify_matrix_1 (D.exists_exponential_summability y) = H at this
    simp [ad_smul_of_comm_ring, this]
  have c : ∀ x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ x *ᵥ (I • block_mem_lie_algebra_iff a) = 0 := fun x m =>
    adjoint_commutator_estimate (B := adjoint_conjugate_bracket_coordinates y) inf_le_right x m _ (smul_mem _ _ (block_mem_of_residue.2 map_tensor_action_1))
  have m : I • block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) := smul_mem _ _ (block_mem_of_residue.2 multiindex_coefficient)
  have h_le_4472 : ∀ x, ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x = ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul_of_comm_ring, _root_.smul_pow, ad_cube_eq_neg (pt_mem_of_mem_chart hy), I_pow_three, neg_smul_neg]
  have e' : I • block_mem_lie_algebra_iff b = I • block_mem_lie_algebra_iff y - I • block_mem_lie_algebra_iff a := by rw [← e]; ext i; simp [block_mem_lie_algebra_iff, mul_add]
  have st : ∀ x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) := lie_subspace_of_subspace (small_range_sequence_of_det hy).2.1 _ m
  have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ (I • block_mem_lie_algebra_iff b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • block_mem_lie_algebra_iff b) =
      ad D.L ℂ (ad D.L ℂ (I • block_mem_lie_algebra_iff y) *ᵥ x) := fun x m => by
    rw [← ad_mul_vec_eq_commutator, e', ad_sub_1, sub_mulVec, ad_mul_vec_eq_neg_swap (I • block_mem_lie_algebra_iff a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := exists_intermediate_field_with_indep_generators ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ∃ Y' ∈ ad D.L ℂ '' exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y),
    Y * Y' - Y' * Y = Z}).comap (matrix_to_derivation_polynomial D.L ℂ))
  have g := fun (l : ℂ) w => eigenvalue_bound_and_factorial_integrality (X := ad D.L ℂ (I • block_mem_lie_algebra_iff b)) (linear_map_mem_of_span (fun x a => (q x).1 (derived_span_le_of_brackets_mem (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, smooth_mollifier_commutator_deriv_bound a, rfl⟩, _, ⟨_, smooth_mollifier_commutator_deriv_bound b, rfl⟩, by rw [← ad_mul_vec_eq_commutator, complexify_ad_mul_vec]; rfl⟩)) a)) (smul_mem _ I (block_mem_of_residue.2 combine_algebra_blocks)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), h_le_4472]) (l := l) (v := w)
  have exists_residue_unit_generator := ad_mul_vec_eq_commutator (L := D.L) (I • block_mem_lie_algebra_iff y) (I • block_mem_lie_algebra_iff a)
  rw [c _ m, ad_zero_2, eq_comm, sub_eq_zero] at exists_residue_unit_generator
  rw [e', ad_sub_1, Fintype.card_fin] at g
  rw [ad_smul_of_comm_ring, smul_mulVec] at h
  have pair_eq_code_of_equality : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t pair_eq_code_of_equality).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ pair_eq_code_of_equality h
  generalize ad D.L ℂ (I • block_mem_lie_algebra_iff y) = Y at g exists_residue_unit_generator h_le_4472
  generalize ad D.L ℂ (I • block_mem_lie_algebra_iff a) = A at g exists_residue_unit_generator h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← exists_residue_unit_generator, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, wei_121, tez_100, twm_100⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, h_le_4472, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w wei_121 (by rw [sub_mulVec, tez_100, twm_100, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem conjugate_matrix_action_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (D : IsHypersurfacePresentation) : ∃ c : ℕ, ∀ y ∈ D.X, exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, map_tensor_action_1, b, combine_algebra_blocks, e⟩ := mem_sup.1 (derivation_residue_sup.le (derivation_residue_set_le_iff.2 (dist_le_of_rare_residue_error hy).ge (small_range_sequence_of_det hy).2.2))
  have k := factorial_scaled_ad_integral_realization hy map_tensor_action_1 combine_algebra_blocks e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := exists_intermediate_field_with_indep_generators (span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)})
  have l : Q ≤ adjoint_conjugate_bracket_coordinates y := fun x m => mem_residue_set_iff.1 (block_mem_of_residue.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ exists_uniform_bound_of_small_sq_integral Q := bounded_generated_family_transfer (fun _ => finite_scale_index.analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2) (W := span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨comp_aut_mem τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], IntegralMatrixRealization,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : complex_coordinate_condition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complex_coordinates_of_rat] at m ⊢; exact smooth_mollifier_commutator_deriv_bound ((q x).2 m)
  have l' : Q ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) ≤ D.subobject_of_weighted_submodule y := sup_le (l.trans inf_le_left) (mollify_support_and_fderiv hy)
  have s : D.subobject_of_weighted_submodule y ≤ Q ⊔ D.aev_100 (D.subobject_of_weighted_submodule y) := sInf_le ⟨fun _ a _ b => mem_sup_right (ad_mem_derived_subspace (l' a) (l' b)),
    derivation_residue_sup.ge (mem_sup.2 ⟨a, block_mem_of_residue.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (block_mem_of_residue.2 map_tensor_action_1)), k⟩)))), b, combine_algebra_blocks, e⟩)⟩
  refine linear_map_mem_of_span fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, tez_100, rfl⟩ := mem_sup.1 (s m.1)
  rwa [vanishing_of_subobject_orthogonality hy tez_100 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem valuation_estimate_square_eq_neg_one {g : ℕ} {τ : SiegelGeometry.WittCoordinateLift g} (h : τ ∈ SiegelGeometry.exi_130 g) : SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.complex_of_rooted_direction_system τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold SiegelGeometry.complex_of_rooted_direction_system
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def GermExpressionBound : Prop := ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, (∀ x' ∈ exists_uniform_bound_of_small_sq_integral U, σ (exists_integral_commutator_expansion D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.exi_101 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem GermExpressionBound.exists_invertible_matrix_of_embeddings [FiniteDimensional ℂ E] (s : GermExpressionBound y U σ) (i : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ ∧ Set.InjOn σ (exists_uniform_bound_of_small_sq_integral U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem mem_sup_iff_sub_mem : exists_uniform_bound_of_small_sq_integral (A ⊔ B) ≤ exists_uniform_bound_of_small_sq_integral A ⊔ exists_uniform_bound_of_small_sq_integral B := by
  obtain ⟨Q, q⟩ := exists_intermediate_field_with_indep_generators (exists_uniform_bound_of_small_sq_integral A ⊔ exists_uniform_bound_of_small_sq_integral B)
  exact linear_map_mem_of_span fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (smooth_mollifier_commutator_deriv_bound a)))
    (fun x a => (q x).2 (mem_sup_right (smooth_mollifier_commutator_deriv_bound a))) a)
theorem weighted_projection_expansion (h : D.lie_subspace_compatible A y) {x : complex_coordinate_condition D.n ℂ} (a : x ∈ exists_uniform_bound_of_small_sq_integral A) : D.exi_101 y *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral A ∧ D.pm y *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral A := by
  have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral A, D.complex_structure_intertwine y *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral A := linear_map_mem_of_span (W := (exists_uniform_bound_of_small_sq_integral A).comap (D.complex_structure_intertwine y).mulVecLin) fun x a =>
    (congrArg (· ∈ exists_uniform_bound_of_small_sq_integral A) (complexify_ad_mul_vec_1 y (cartier_operator_of_perfect_field x))).mp (block_mem_of_residue.2 (h.2.2 x a))
  simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem GermExpressionBound.ext (s : GermExpressionBound y A σ) (h : D.lie_subspace_compatible A y) (h' : D.lie_subspace_compatible B y) (c : B ≤ D.exists_common_valuation_denominator A) {π : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ}
    (p : ∀ a ∈ exists_uniform_bound_of_small_sq_integral A, ∀ b ∈ exists_uniform_bound_of_small_sq_integral B, π (a + b) = a) : GermExpressionBound y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, map_tensor_action_1, b, combine_algebra_blocks, rfl⟩ := mem_sup.1 (mem_sup_iff_sub_mem m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (mem_sup_iff_sub_mem m)
    simp only [LinearMap.comp_apply]
    rw [p a map_tensor_action_1 b combine_algebra_blocks, p a' ma' b' mb', ← (s a map_tensor_action_1).1 a' ma', ← p _ (lie_subspace_of_subspace h.2.1 a map_tensor_action_1 a' ma') _ (lie_subspace_of_subspace h'.2.1 b combine_algebra_blocks b' mb')]
    simp only [exists_integral_commutator_expansion, ad_add_3, add_mulVec, mulVec_add, adjoint_commutator_estimate c a map_tensor_action_1 b' mb', ad_mul_vec_eq_neg_swap b a', adjoint_commutator_estimate c a' ma' b combine_algebra_blocks, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (comp_aut_mem τ map_tensor_action_1) _ (comp_aut_mem τ combine_algebra_blocks)]
  exact (s a map_tensor_action_1).2 (e.imp (fun e => by rw [← p _ (weighted_projection_expansion h map_tensor_action_1).1 _ (weighted_projection_expansion h' combine_algebra_blocks).1, ← mulVec_add, e, p a map_tensor_action_1 b combine_algebra_blocks])
    fun e => by rw [← p _ (weighted_projection_expansion h map_tensor_action_1).2 _ (weighted_projection_expansion h' combine_algebra_blocks).2, ← mulVec_add, e, p a map_tensor_action_1 b combine_algebra_blocks]) τ
theorem sq_le_sum_coeff_mul_sum_norm {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem logarithmic_size_estimate {g : ℕ} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} (h : Real D U ρ y τ) :
    GermExpressionBound y U (matrix_lattice_of_coprime_level ρ ℂ) ∧ ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, matrix_lattice_of_coprime_level ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [complex_coordinates_of_rat, matrix_extension_rat_cast]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (smooth_bilinear_compact_bound ((toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L ℂ).compr₂ (matrix_lattice_of_coprime_level ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (matrix_lattice_of_coprime_level ρ ℂ) (matrix_lattice_of_coprime_level ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => coordinate_sq_le_inv_diag fun φ => i (mem_cell_iff_scaled_bounds.1 m φ) (zero_mem U) ?_⟩
  · change matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ _ *ᵥ _) - (matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _ - matrix_lattice_of_coprime_level ρ ℂ _ * matrix_lattice_of_coprime_level ρ ℂ _) = 0
    rw [complexify_ad_mul_vec, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have add_le_mul_add_div : ∀ x, complexify_matrix_1 (r x) = matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff x) := fun x => (congrArg complexify_matrix_1 ((mul_vec_mem_of_generators (U := ⊤) (W := LinearMap.eqLocus r (matrix_lattice_of_coprime_level ρ ℝ))).2
      (fun x _ => (r1 x).trans (rational_lattice_map_cast ρ x).symm) mem_derivation_residue_set_top)).trans (complex_matrix_lattice_eq_map_real ρ x).symm
    have k : complexify_matrix_1 (SiegelGeometry.complex_of_rooted_direction_system τ) * matrix_lattice_of_coprime_level ρ ℂ x - matrix_lattice_of_coprime_level ρ ℂ x * complexify_matrix_1 (SiegelGeometry.complex_of_rooted_direction_system τ) = (2 : ℂ) • matrix_lattice_of_coprime_level ρ ℂ (D.complex_structure_intertwine y *ᵥ x) :=
      linear_map_mem_of_span (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (complexify_matrix_1 (SiegelGeometry.complex_of_rooted_direction_system τ)) - LinearMap.mulRight ℂ (complexify_matrix_1 (SiegelGeometry.complex_of_rooted_direction_system τ))) ∘ₗ matrix_lattice_of_coprime_level ρ ℂ)
        ((2 : ℂ) • matrix_lattice_of_coprime_level ρ ℂ ∘ₗ (D.complex_structure_intertwine y).mulVecLin)) (fun x a => by
          have := congrArg complexify_matrix_1 (r2 _ (rational_cast_mem_real_span a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, add_le_mul_add_div, add_le_mul_add_div, complexify_ad_mul_vec_1, ← two_smul ℂ] at this
          exact this) m
    have h_le_4472 : D.complex_structure_intertwine y * D.complex_structure_intertwine y ^ 2 = -D.complex_structure_intertwine y := (pow_succ' _ 2).symm.trans (ad_cube_eq_neg (pt_mem_of_mem_chart t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.complex_structure_intertwine y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, h_le_4472, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show matrix_lattice_of_coprime_level ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (matrix_lattice_of_coprime_level ρ ℂ x) by
      ext; simp [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      sq_le_sum_coeff_mul_sum_norm (by rw [← map_mul, valuation_estimate_square_eq_neg_one s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, padic_operator_condition (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, homogeneous_relation_matrix⟩ := wellFounded_gt.has_min {U : RootCorootAxioms D.n | D.lie_subspace_compatible U y ∧ U ≤ D.aev_100 (D.subobject_of_weighted_submodule y) ∧
    ∃ (m : ℕ) (σ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible m ℂ), is_subalgebra_orbit_image y U σ ∧ Set.InjOn σ (exists_uniform_bound_of_small_sq_integral U)} ⟨⊥, exists_spanning_field_generators hy bot_le (by simp), bot_le,
      GermExpressionBound.exists_invertible_matrix_of_embeddings (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => coordinate_sq_le_inv_diag (mem_cell_iff_scaled_bounds.1 a)⟩
  refine ⟨_, U, ⟨eq_zero_of_mem_kernel (lie_compatible_inf (lie_compatible_subobject hy) (mollify_support_and_fderiv hy) n) inf_le_left, inf_le_left.trans (mollify_support_and_fderiv hy), fun V l' n0 g ρ τ r => ?_⟩,
    eq_zero_of_mem_kernel n l, split (lie_compatible_subobject hy) (mollify_support_and_fderiv hy) n (derived_span_le_of_brackets_mem n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => geometric_reduction_of_scalar_tower n l a (l' b).2
  have exists_square_decomposition_of_quartic := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((exists_uniform_bound_of_small_sq_integral V).mkQ ∘ₗ (exists_uniform_bound_of_small_sq_integral U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (coordinate_sq_le_inv_diag fun φ => d _ (mem_cell_iff_scaled_bounds.1 x.2 φ) (mem_cell_iff_scaled_bounds.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ, ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, π (a + b) = a :=
    ⟨(exists_uniform_bound_of_small_sq_integral U).subtype ∘ₗ f ∘ₗ (exists_uniform_bound_of_small_sq_integral V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ exists_uniform_bound_of_small_sq_integral V, ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := GermExpressionBound.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (logarithmic_size_estimate r).1.ext r.1.1 n (fun u a => mem_matrix_centralizer_iff.2 fun v b => by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine homogeneous_relation_matrix (U ⊔ V) ⟨exists_spanning_field_generators hy (exists_square_decomposition_of_quartic.trans (mollify_support_and_fderiv hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (eval_eq_zero_of_mapped_theta_vanishing n x a v c)) fun v c => mem_sup_right (eval_eq_zero_of_mapped_theta_vanishing r.1.1 x a v c), exists_square_decomposition_of_quartic,
    GermExpressionBound.exists_invertible_matrix_of_embeddings (σ := (σ ∘ₗ π).prod (matrix_lattice_of_coprime_level ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, map_tensor_action_1, b, combine_algebra_blocks, rfl⟩ := mem_sup.1 (mem_sup_iff_sub_mem c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : matrix_lattice_of_coprime_level ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a map_tensor_action_1 b combine_algebra_blocks] at e1
  rw [add_comm, p' b combine_algebra_blocks a map_tensor_action_1] at e2
  rw [i map_tensor_action_1 (zero_mem _) e1, (logarithmic_size_estimate r).2 b combine_algebra_blocks e2, add_zero]

end finite_scale_index.BinaryPolynomial_1.OrthogonalIdempotentDecomposition
