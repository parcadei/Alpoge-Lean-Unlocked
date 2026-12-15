import P.IsolateWeightComponent_M45588
import P.EqZeroOfOrthogonalBrackets_M56325
import P.FieldRangeLeOfRatiosGenerate_M17013

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1 Polynomial
open Lie (exists_integral_commutator_expansion)
open scoped ComplexOrder
def ScaleDominates (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem scale_dominates_mul_factorial {c c' d e : ℕ} {t : ℂ} (h : ScaleDominates c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : ScaleDominates (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem scale_dominates_trace {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → ScaleDominates c c' t) (c0 : 0 < c) :
    ScaleDominates c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have pair_eq_code_of_equality : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ pair_eq_code_of_equality t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ pair_eq_code_of_equality e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := scaled_piece_mem_homogeneous_image (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := valuation_comparison_of_local_agreement (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem matrix_bound_of_spectral_control {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → map_mod_principal ℂ x *ᵥ v = t • v → ScaleDominates c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, ScaleDominates c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := aeval_pow_eq_zero_of_eigenvalue_roots (X := map_mod_principal ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
structure DualLieFrames (U : RootCorootAxioms D.n) {κ : Type} [Fintype κ] (x x' : κ → complex_coordinate_condition D.n ℂ) : Prop where
  m : ∀ j, x j ∈ exists_uniform_bound_of_small_sq_integral U ∧ x' j ∈ exists_uniform_bound_of_small_sq_integral U
  e : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ x j) • x' j = a
theorem DualLieFrames.ope_100 {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → complex_coordinate_condition D.n ℂ} {u u' : κ' → complex_coordinate_condition D.n ℂ}
    (f : DualLieFrames U x x') (g : DualLieFrames U u u') (φ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] complex_coordinate_condition D.n ℂ →ₗ[ℂ] N) {A B : complex_coordinate_condition D.n ℂ → complex_coordinate_condition D.n ℂ}
    (h : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, A a ∈ exists_uniform_bound_of_small_sq_integral U ∧ B a ∈ exists_uniform_bound_of_small_sq_integral U) (k : ∀ a b, A a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ b = B b ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem invariant_subspace_of_real_part (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.ultrafilter_bounded U y) {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ derivation_residue_set U ⊓ D.pp y, block_mem_lie_algebra_iff x ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : RootCorootAxioms D.n, ∀ x, x ∈ U' ↔ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [complex_coordinates_of_rat]; rfl⟩
  have d : W ≤ exists_uniform_bound_of_small_sq_integral U' := bounded_generated_family_transfer fx s fun q a => by rw [← complex_coordinates_of_rat] at a ⊢; exact block_mem_of_residue.2 (rational_cast_mem_real_span ((u q).2 a))
  refine linear_map_mem_of_span fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => block_mem_of_residue.1 (d (p x a))) a)
  rw [← real_ad_rat, complexify_ad_mul_vec_1]; exact w _ ((u x).1 a) _ ((u z).1 b)
def complexify_coordinates (n : ℕ) : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℂ := ofRealAm.toLinearMap.compLeft _
theorem map_mem_of_local_bounds (d : D.aev_100 U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : complex_coordinate_condition D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, f (exists_integral_commutator_expansion D.L ℂ x z) ∈ W) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, f x ∈ W := fun _ a =>
  linear_map_mem_of_span (W := W.comap f) (fun x b => linear_map_bracket_condition d (complexify_coordinates _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (complexify_ad_mul_vec_1 x z)).mpr (h _ (block_mem_of_residue.2 b) _ (block_mem_of_residue.2 c))) _ (rational_cast_mem_real_span b)) a
theorem adjoint_intertwining_relation (t : D.lie_subspace_compatible U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ derivation_residue_set U, (R (block_mem_lie_algebra_iff x))ᴴ * H = R' (block_mem_lie_algebra_iff (affine_map_intertwines D.L y *ᵥ x))) : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∃ z ∈ exists_uniform_bound_of_small_sq_integral U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, block_mem_of_residue.2 (affine_map_preserves_subspace t _ (rational_cast_mem_real_span b)), h _ (rational_cast_mem_real_span b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem transpose_ad_mul_twisted_form (h : y ∈ D.X) (x : complex_coordinate_condition D.n ℝ) : (ad D.L ℝ x)ᵀ * D.exists_exponential_summability y = -(D.exists_exponential_summability y * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ x)) := by
  have h_le_4472 := (pt_mem_of_mem_chart h).1
  change _ * -(_ * affine_map_intertwines D.L y) = -(-(_ * affine_map_intertwines D.L y) * _)
  rw [mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_mul, mul_assoc, mul_assoc, parabolic_lie_automorphism_affine h_le_4472, mulVec_mulVec, intertwiner_mul_self h_le_4472, one_mulVec]
section
variable (t : D.lie_subspace_compatible U y) (d : D.aev_100 U = U) {κ : Type} [Fintype κ] {x x' : κ → complex_coordinate_condition D.n ℂ} (f : DualLieFrames U x x')
include f
theorem DualLieFrames.faithful_killing_representation {a b : complex_coordinate_condition D.n ℂ} (m : a ∈ exists_uniform_bound_of_small_sq_integral U) (m' : b ∈ exists_uniform_bound_of_small_sq_integral U) (h : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ z = b ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem eq_zero_of_abelian_ideal {I : Set (complex_coordinate_condition D.n ℂ)} (ist_101 : I ⊆ exists_uniform_bound_of_small_sq_integral U) (ite_101 : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (ite_102 : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : complex_coordinate_condition D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := pos_def_complexification (pt_mem_of_mem_chart t.1).2
  obtain ⟨b, evr_100, blm_100⟩ := adjoint_intertwining_relation t (matrix_to_derivation_polynomial D.L ℂ) (-LinearMap.mulLeft ℂ (complexify_matrix_1 (D.exists_exponential_summability y)) ∘ₗ matrix_to_derivation_polynomial D.L ℂ) (H := complexify_matrix_1 (D.exists_exponential_summability y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [ad_complexification, ad_complexification]
    exact (congrArg (· * _) (complexify_conj_transpose (ad D.L ℝ x))).trans (by rw [← map_mul, transpose_ad_mul_twisted_form t.1, map_neg, map_mul]; rfl)) a (ist_101 m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at blm_100
  change (complexify_matrix_1 (D.exists_exponential_summability y)).PosDef at p
  generalize complexify_matrix_1 (D.exists_exponential_summability y) = H at p blm_100
  have k : ∀ {A B : transform_compatible D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have def_100 : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose blm_100).symm
  refine f.faithful_killing_representation (ist_101 m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine map_mem_of_local_bounds d ((dotProductBilin ℂ ℂ a) ∘ₗ (scaled_mul_mem_filtration D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k blm_100 (k def_100 (by
    rw [ad_mul_vec_eq_neg_swap a z, mulVec_neg, mulVec_neg, ite_102 a m _ (ite_101 b evr_100 _ (ite_101 z c a m)), neg_zero]))
  change a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, this]; simp
end
variable (U) in
def ConvexCoordinateChart : Subalgebra ℂ (transform_compatible D.n ℂ) where
  carrier := {s | ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, s *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral U ∧ ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem adjoint_intertwines_on_subspace {s : transform_compatible D.n ℂ} (h : s ∈ ConvexCoordinateChart U) {x z : complex_coordinate_condition D.n ℂ} (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (b : z ∈ exists_uniform_bound_of_small_sq_integral U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [ad_mul_vec_eq_neg_swap, ← (h x a).2 z b, ad_mul_vec_eq_neg_swap x, mulVec_neg]
def extension_test_set (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.ultrafilter_bounded U y) (d : D.aev_100 U = U) {a : complex_coordinate_condition D.n ℝ}
  (a1 : a ∈ derivation_residue_set U) (a2 : ∀ x ∈ derivation_residue_set U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → complex_coordinate_condition D.n ℂ} (f : DualLieFrames U x x') {R : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, R (exists_integral_commutator_expansion D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem eventually_cubic_difference_relation {ν : complex_coordinate_condition D.n ℂ} (m : ν ∈ exists_uniform_bound_of_small_sq_integral U) (h : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ ν (exists_integral_commutator_expansion D.L ℂ ν (exists_integral_commutator_expansion D.L ℂ ν x)) = exists_integral_commutator_expansion D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ extension_test_set (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := lie_subspace_of_subspace t.1.2.1 ν m
  refine trace_square_factorial_bound (𝒴 := R '' exists_uniform_bound_of_small_sq_integral U) (map_mem_of_local_bounds d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem exists_fixed_tripotent_of_idempotent {e : transform_compatible D.n ℂ} (e1 : e ∈ ConvexCoordinateChart U) (e2 : e * e = e) {v : complex_coordinate_condition D.n ℂ} (v1 : v ∈ exists_uniform_bound_of_small_sq_integral U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ exists_uniform_bound_of_small_sq_integral U, e *ᵥ ν = ν ∧ (∀ x ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ ν (exists_integral_commutator_expansion D.L ℂ ν (exists_integral_commutator_expansion D.L ℂ ν x)) = exists_integral_commutator_expansion D.L ℂ ν x) ∧
      ∃ x ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ ν x ≠ 0 := by
  have s := lie_subspace_of_subspace t.1.2.1
  have coeff_add_2 := Submodule.smul_mem _ I (block_mem_of_residue.2 a1)
  have a3 : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ (I • block_mem_lie_algebra_iff a) z = I • D.complex_structure_intertwine y *ᵥ z := fun z b => by
    rw [exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec]
    exact congrArg _ (linear_map_mem_of_span (W := LinearMap.eqLocus (ad D.L ℂ (block_mem_lie_algebra_iff a)).mulVecLin (D.complex_structure_intertwine y).mulVecLin)
      (fun x b => (complexify_ad_mul_vec_1 _ _).symm.trans ((congrArg block_mem_lie_algebra_iff (a2 _ (rational_cast_mem_real_span b))).trans (complexify_ad_mul_vec_1 _ _))) b)
  have curve_point_vanishing_of_fiber_hypotheses : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ (I • block_mem_lie_algebra_iff a) (exists_integral_commutator_expansion D.L ℂ (I • block_mem_lie_algebra_iff a) (exists_integral_commutator_expansion D.L ℂ (I • block_mem_lie_algebra_iff a) x)) = exists_integral_commutator_expansion D.L ℂ (I • block_mem_lie_algebra_iff a) x := fun x b => by
    rw [a3 _ (s _ coeff_add_2 _ (s _ coeff_add_2 x b)), a3 _ (s _ coeff_add_2 x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', IsHypersurfacePresentation.complex_structure_intertwine, ad_cube_eq_neg (pt_mem_of_mem_chart t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • block_mem_lie_algebra_iff a = μ at coeff_add_2 a3 curve_point_vanishing_of_fiber_hypotheses
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, e *ᵥ (τ ∘ exists_integral_commutator_expansion D.L ℂ μ x) = 0 := fun τ x b => by
    have m := comp_aut_mem τ coeff_add_2
    rw [map_commutator_expansion_1, exists_integral_commutator_expansion, ← adjoint_intertwines_on_subspace e1 m (comp_aut_mem τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (comp_aut_mem τ b)
    have := congrArg (τ ∘ ·) (curve_point_vanishing_of_fiber_hypotheses _ (comp_aut_mem τ.symm b))
    simp only [map_commutator_expansion_1, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ exists_integral_commutator_expansion D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, adjoint_intertwines_on_subspace e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show exists_integral_commutator_expansion D.L ℂ _ x = e *ᵥ exists_integral_commutator_expansion D.L ℂ (τ ∘ μ) x from adjoint_intertwines_on_subspace e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (complex_coordinate_condition D.n ℂ) :=
    { carrier := {x | x ∈ exists_uniform_bound_of_small_sq_integral U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : complex_coordinate_condition D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((invariant_subspace_of_real_part fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨comp_aut_mem τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨block_mem_of_residue.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [map_commutator_expansion_1, exists_integral_commutator_expansion, (e1 _ (comp_aut_mem τ c.1)).2 _ (comp_aut_mem τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (block_mem_of_residue.2 (ad_mem_of_mem_derivation_residue t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, ad_sq_eq_neg t.1.1 b.2, smul_smul, I_mul_I,
      show block_mem_lie_algebra_iff (-x) = -block_mem_lie_algebra_iff x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem scale_dominates_trace_sum_mul : ScaleDominates ((Fintype.card ι).factorial ^ 2 * (extension_test_set D.n).factorial)
    (D.n * (extension_test_set (Fintype.card ι) * D.n.factorial ^ 2 * (extension_test_set D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have exists_subst_hom_preserving_constant := lie_subspace_of_subspace t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : transform_compatible D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have cont_diff_at_smul_fderiv_apply : ∀ v, s *ᵥ v ∈ exists_uniform_bound_of_small_sq_integral U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, (s *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, scaled_pairing_comm z, mul_comm (trace _)]
  have sc : s ∈ ConvexCoordinateChart U := fun v b => ⟨cont_diff_at_smul_fderiv_apply v, fun z c => f.faithful_killing_representation (cont_diff_at_smul_fderiv_apply _) (exists_subst_hom_preserving_constant z c _ (cont_diff_at_smul_fderiv_apply v)) fun w e => by
    rw [sk _ w e, ad_skew_adjoint, sk v (ad D.L ℂ z *ᵥ w) (exists_subst_hom_preserving_constant z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← trace_ratio_eq, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using scale_dominates_trace (s := s) (c := (Fintype.card ι).factorial ^ 2 * (extension_test_set D.n).factorial)
    (c' := extension_test_set (Fintype.card ι) * D.n.factorial ^ 2 * (extension_test_set D.n).factorial) (fun l v v0 h => by
    by_cases analytic_at_of_local_condition : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [analytic_at_of_local_condition]⟩
    have v1 : v ∈ exists_uniform_bound_of_small_sq_integral U := (Submodule.smul_mem_iff _ analytic_at_of_local_condition).1 (h ▸ cont_diff_at_smul_fderiv_apply v)
    have n1 := sub_mem sc ((ConvexCoordinateChart U).smul_mem (one_mem _) l)
    have power_growth_estimate_of_le_pow : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 power_growth_estimate_of_le_pow
    obtain ⟨e, e1, e2, spe_100, w, -, finite_prime_condition_of_max_valuation_diff⟩ := lie_representation_subquotient n
    replace e1 : e ∈ ConvexCoordinateChart U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, shifted_commutator_sandwich_eq_zero, mul_106, u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_fixed_tripotent_of_idempotent fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 finite_prime_condition_of_max_valuation_diff), sub_mulVec, one_mulVec, ← mulVec_mulVec, (power_growth_estimate_of_le_pow v).2 h, mulVec_zero, sub_zero])
    have polynomial_bound_by_sixth_power : ∀ k, (∀ v ∈ exists_uniform_bound_of_small_sq_integral U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← shifted_commutator_sandwich_eq_zero, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => eq_zero_of_abelian_ideal t.1 d f (I := (n ^ (k + 1) * e).mulVec '' exists_uniform_bound_of_small_sq_integral U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, exists_subst_hom_preserving_constant w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, adjoint_intertwines_on_subspace n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, ist_101, ite_101, -⟩ := eventually_cubic_difference_relation t d r m mul_106
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := eventually_cubic_difference_relation t d (R := matrix_to_derivation_polynomial D.L ℂ) (fun x _ z _ => ad_mul_vec_eq_commutator x z) m mul_106
    rw [Fintype.card_fin] at derivation_coordinate_eq_sum deriv_eq_sub_base_value
    refine scale_dominates_mul_factorial ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ ist_101, ?_⟩ (Nat.pos_of_ne_zero fun eventually_eq_of_equal_invariants => mem_subfield_of_algebraic_sequence ?_) derivation_coordinate_eq_sum
    · rw [← sk ν ν m, (power_growth_estimate_of_le_pow ν).1 (polynomial_bound_by_sixth_power _ fun v _ => by rw [pow_succ', mul_assoc, spe_100, mul_zero, zero_mulVec]), smul_dotProduct, dot_killing_mul_vec_eq_trace_2,
        smul_eq_mul] at ite_101
      rw [← ad_eq_structure_matrix] at deriv_eq_sub_base_value
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * ite_101 - (Fintype.card ι).factorial ^ 2 * l * deriv_eq_sub_base_value
    · have q := mul_106 u u1
      generalize exists_integral_commutator_expansion D.L ℂ ν u = Y at q
      have bracket_quadratic_form_le : exists_integral_commutator_expansion D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (tensor_valuation_bound eventually_eq_of_equal_invariants 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (tensor_valuation_bound eventually_eq_of_equal_invariants (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left bracket_quadratic_form_le))) (by positivity)

end finite_scale_index.ClosedProjectiveEmbedding
