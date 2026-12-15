import P.ExistsRingMapsWithNilpotentImages_M85509
import P.ExistsOrthonormalBasisOfPosDef_M56236
import P.ProjCompSmulAdd_M30473

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1 Polynomial
open Lie (exists_integral_commutator_expansion)
open scoped ComplexOrder
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {m : ℕ} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] transform_compatible m ℚ}

open scoped MatrixOrder in
theorem pos_def_complexification {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (complexify_matrix_1 H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← complexify_conj_transpose]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map complexify_matrix_1))
theorem pt_mem_of_mem_chart (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem affine_action_eq_add_double_ad (x : complex_coordinate_condition D.n ℝ) : affine_map_intertwines D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem affine_map_preserves_subspace (h : D.lie_subspace_compatible U y) : ∀ x ∈ derivation_residue_set U, affine_map_intertwines D.L y *ᵥ x ∈ derivation_residue_set U := fun x a => by
  rw [affine_action_eq_add_double_ad]; exact add_mem a (Submodule.smul_mem _ _ (ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 x a)))
theorem quadratic_form_neg_on_centralizer (h : y ∈ D.X) {x : complex_coordinate_condition D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ x < 0 := by
  have := (pt_mem_of_mem_chart h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem linear_map_bracket_condition (d : D.aev_100 U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : complex_coordinate_condition D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ derivation_residue_set U, f x ∈ W := by
  refine (mul_vec_mem_of_generators (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (rational_cast_mem_real_span a) _ (rational_cast_mem_real_span b)
  rwa [real_ad_rat] at this
theorem eq_zero_of_orthogonal_brackets (h : D.lie_subspace_compatible U y) (d : D.aev_100 U = U) {z : complex_coordinate_condition D.n ℝ} (a : z ∈ derivation_residue_set U)
    (o : ∀ x ∈ derivation_residue_set U, ∀ x' ∈ derivation_residue_set U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (quadratic_form_neg_on_centralizer h.1 n).ne (by
  rw [scaled_pairing_comm]
  exact linear_map_bracket_condition d ((dotProductBilin ℝ ℝ).flip (scaled_mul_mem_filtration D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (affine_map_preserves_subspace h z a))
theorem complexify_representation_matrix (x : complex_coordinate_condition D.n ℝ) : matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff x) = complexify_matrix_1 (matrix_lattice_of_coprime_level ρ ℝ x) := complex_matrix_lattice_eq_map_real ρ x
theorem representation_bracket_eq_commutator (s : is_subalgebra_orbit_image y U (matrix_lattice_of_coprime_level ρ ℂ)) {x z : complex_coordinate_condition D.n ℝ} (a : x ∈ derivation_residue_set U) (b : z ∈ derivation_residue_set U) :
    matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ x *ᵥ z) = matrix_lattice_of_coprime_level ρ ℝ x * matrix_lattice_of_coprime_level ρ ℝ z - matrix_lattice_of_coprime_level ρ ℝ z * matrix_lattice_of_coprime_level ρ ℝ x := complexify_matrix_injective (by
  rw [← complexify_representation_matrix, complexify_ad_mul_vec_1, (s _ (block_mem_of_residue.2 a)).1 _ (block_mem_of_residue.2 b), map_sub, map_mul, map_mul, complexify_representation_matrix, complexify_representation_matrix])
variable (t : D.lie_subspace_compatible U y) (d : D.aev_100 U = U) (s : is_subalgebra_orbit_image y U (matrix_lattice_of_coprime_level ρ ℂ)) (i : Set.InjOn (matrix_lattice_of_coprime_level ρ ℂ) (exists_uniform_bound_of_small_sq_integral U))
include t d s i
theorem gram_form_eq_quadratic_of_sum (w : polynomial_valuation_condition_2) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : transform_compatible m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U)) Set.univ) :
    ∃ H : transform_compatible m ℝ, H.PosDef ∧ ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level ρ ℝ x)ᵀ * H = -(H * matrix_lattice_of_coprime_level ρ ℝ (affine_map_intertwines D.L y *ᵥ x)) := by
  have h_le_4472 := (pt_mem_of_mem_chart t.1).1
  have e : Algebra.adjoin ℂ (matrix_lattice_of_coprime_level ρ ℂ '' exists_uniform_bound_of_small_sq_integral U) = Algebra.adjoin ℂ (Set.range fun x : derivation_residue_set U => complexify_matrix_1 (matrix_lattice_of_coprime_level ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine linear_map_mem_of_span (W := (Algebra.adjoin ℂ (Set.range fun x : derivation_residue_set U => complexify_matrix_1 (matrix_lattice_of_coprime_level ρ ℝ x))).toSubmodule.comap (matrix_lattice_of_coprime_level ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, rational_cast_mem_real_span a⟩, (complexify_representation_matrix _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, block_mem_of_residue.2 x.2, complexify_representation_matrix _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : derivation_residue_set U →ₗ[ℝ] derivation_residue_set U →ₗ[ℝ] derivation_residue_set U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, lie_sub_of_sub t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [exists_integral_commutator_expansion, Submodule.coe_add, ad_add_3, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [exists_integral_commutator_expansion, Submodule.coe_smul, ad_smul_of_comm_ring, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [exists_integral_commutator_expansion, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [exists_integral_commutator_expansion, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : derivation_residue_set U →ₗ[ℝ] derivation_residue_set U, ∀ x, (θ x).1 = affine_map_intertwines D.L y *ᵥ x :=
    ⟨(affine_map_intertwines D.L y).mulVecLin.restrict (affine_map_preserves_subspace t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (derivation_residue_set U), ∀ x z, κ x z = x.1 ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (scaled_mul_mem_filtration D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := residue_polynomial_specialization w β θ κ (matrix_lattice_of_coprime_level ρ ℝ ∘ₗ (derivation_residue_set U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, ad_mul_vec_eq_neg_swap]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, intertwiner_mul_self h_le_4472, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (parabolic_lie_automorphism_affine h_le_4472).exists_integral_commutator_expansion])) (fun x z => by rw [hκ, hκ, scaled_pairing_comm])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, ad_skew_adjoint, ad_mul_vec_eq_neg_swap u.1, neg_dotProduct, scaled_pairing_comm])
    (fun x z => by
      simp only [hκ, hθ, affine_action_eq_add_double_ad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ad_skew_adjoint, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact quadratic_form_neg_on_centralizer t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (eq_zero_of_orthogonal_brackets t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (block_mem_of_residue.2 x.2) (block_mem_of_residue.2 z.2) (by
      rw [complexify_representation_matrix, complexify_representation_matrix]; exact congrArg complexify_matrix_1 o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (representation_bracket_eq_commutator s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem adjoint_compatibility_of_pos_def {H : transform_compatible m ℝ} (p : H.PosDef) (h : ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level ρ ℝ x)ᵀ * H = -(H * matrix_lattice_of_coprime_level ρ ℝ (affine_map_intertwines D.L y *ᵥ x)))
    {a : complex_coordinate_condition D.n ℝ} (a1 : a ∈ derivation_residue_set U) (a2 : ∀ x ∈ derivation_residue_set U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = matrix_lattice_of_coprime_level ρ ℝ a * aeval (matrix_lattice_of_coprime_level ρ ℝ a * matrix_lattice_of_coprime_level ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ derivation_residue_set U ⊓ D.pp y, J * matrix_lattice_of_coprime_level ρ ℝ x = matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ matrix_lattice_of_coprime_level ρ ℝ x * J = -matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have coeff_add_2 := block_mem_of_residue.2 a1
  have a3 : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, exists_integral_commutator_expansion D.L ℂ (block_mem_lie_algebra_iff a) z = D.complex_structure_intertwine y *ᵥ z := linear_map_mem_of_span (W := LinearMap.eqLocus (ad D.L ℂ (block_mem_lie_algebra_iff a)).mulVecLin
    (D.complex_structure_intertwine y).mulVecLin) fun x b => (complexify_ad_mul_vec_1 _ _).symm.trans ((congrArg block_mem_lie_algebra_iff (a2 _ (rational_cast_mem_real_span b))).trans (complexify_ad_mul_vec_1 _ _))
  have m : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, -I • D.complex_structure_intertwine y *ᵥ z ∈ exists_uniform_bound_of_small_sq_integral U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ lie_subspace_of_subspace t.2.1 _ coeff_add_2 z b)
  have k : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, -I • matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff a) * matrix_lattice_of_coprime_level ρ ℂ z - matrix_lattice_of_coprime_level ρ ℂ z * -I • matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff a) = matrix_lattice_of_coprime_level ρ ℂ (-I • D.complex_structure_intertwine y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ coeff_add_2).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff x))ᴴ * complexify_matrix_1 H = complexify_matrix_1 H * matrix_lattice_of_coprime_level ρ ℂ (-block_mem_lie_algebra_iff (affine_map_intertwines D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, complexify_representation_matrix, complexify_representation_matrix, complexify_conj_transpose, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := root_weight_of_positive_form (μ := -I • matrix_lattice_of_coprime_level ρ ℂ (block_mem_lie_algebra_iff a)) (𝔘 := (exists_uniform_bound_of_small_sq_integral U).map (matrix_lattice_of_coprime_level ρ ℂ)) (H := complexify_matrix_1 H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, lie_subspace_of_subspace t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [complexify_representation_matrix]
      refine linear_map_bracket_condition d (complexify_matrix_1.toLinearMap ∘ₗ matrix_lattice_of_coprime_level ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, block_mem_of_residue.2 b, rfl⟩, _, ⟨_, block_mem_of_residue.2 c, rfl⟩, by
        rw [← (s _ (block_mem_of_residue.2 b)).1 _ (block_mem_of_residue.2 c), ← complexify_ad_mul_vec_1]; exact complexify_representation_matrix _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ x = -(D.complex_structure_intertwine y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', IsHypersurfacePresentation.complex_structure_intertwine, ad_cube_eq_neg (pt_mem_of_mem_chart t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (eigenvector_fixed_by_either_projector c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (pos_def_complexification p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, affine_action_eq_add_double_ad, ← a2 a a1, ad_mul_vec_self_1, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (block_mem_of_residue.2 (affine_map_preserves_subspace t _ (rational_cast_mem_real_span b))), rfl⟩, h' _ (rational_cast_mem_real_span b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J blo_104 => ?_⟩
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hr (complexify_matrix_1 J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, complexify_representation_matrix, blo_104, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨complexify_matrix_injective (by simpa only [map_mul, map_neg] using derivation_coordinate_eq_sum), fun x b => ?_⟩
  have tensor_valuation_bound := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (block_mem_of_residue.2 b.1) (Submodule.smul_mem _ (I * c) (block_mem_of_residue.2 (ad_mem_of_mem_derivation_residue t.2.2 x b.1)))
    exact deriv_eq_sub_base_value _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, IsHypersurfacePresentation.complex_structure_intertwine, mulVec_sub, mulVec_smul, ad_complexification, ← complexify_mul_vec_1, ← complexify_mul_vec_1, ad_sq_eq_neg t.1 b.2,
        show block_mem_lie_algebra_iff (-x) = -block_mem_lie_algebra_iff x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := tensor_valuation_bound 1 (.inl rfl)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := tensor_valuation_bound (-1) (.inr rfl)
  simp only [map_sub, map_smul, complexify_representation_matrix, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 bracket_quadratic_form_le definable_formula_exists_arrays
  constructor <;> apply complexify_matrix_injective <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • bracket_quadratic_form_le
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • definable_formula_exists_arrays

end finite_scale_index.ClosedProjectiveEmbedding
