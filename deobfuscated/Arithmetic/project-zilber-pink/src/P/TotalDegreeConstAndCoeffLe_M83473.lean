import P.ExistsFixedTripotentOfIdempotent_M72723

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex finite_scale_index.L finite_scale_index.BinaryPolynomial_1 Polynomial
open Lie (exists_integral_commutator_expansion)
open scoped ComplexOrder
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem map_mod_principal_mul_vec {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    map_mod_principal K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem filtration_base_change (K : Type) [Field K] [CharZero K] : scaled_mul_mem_filtration D.L K = map_mod_principal K (scaled_mul_mem_filtration D.L ℚ) := by ext; simp [scaled_mul_mem_filtration]
theorem dual_frame_expansion_exists {κ : Type} [Fintype κ] {x x' : κ → complex_coordinate_condition D.n ℝ} (m : ∀ j, x j ∈ derivation_residue_set U ∧ x' j ∈ derivation_residue_set U) (e : ∀ a ∈ U,
    ∑ j, (cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x' j) • x j = cartier_operator_of_perfect_field a ∧ ∑ j, (cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x j) • x' j = cartier_operator_of_perfect_field a) :
    DualLieFrames U (fun j => block_mem_lie_algebra_iff (x j)) fun j => block_mem_lie_algebra_iff (x' j) := by
  have : ∀ {x x' : κ → complex_coordinate_condition D.n ℝ}, (∀ a ∈ U, ∑ j, (cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x' j) • x j = cartier_operator_of_perfect_field a) →
      ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ block_mem_lie_algebra_iff (x' j)) • block_mem_lie_algebra_iff (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (scaled_mul_mem_filtration D.L ℂ *ᵥ block_mem_lie_algebra_iff (x' j))).smulRight (block_mem_lie_algebra_iff (x j))) a =
      ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ block_mem_lie_algebra_iff (x' j)) • block_mem_lie_algebra_iff (x j) := fun a => by simp
    rw [← k]
    refine linear_map_mem_of_span (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [complex_filtration_equals_real_image, block_mem_lie_algebra_iff, dotProduct, mulVec]
  exact ⟨fun j => ⟨block_mem_of_residue.2 (m j).1, block_mem_of_residue.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem adjoint_pairing_transfer (x z : complex_coordinate_condition D.n ℝ) : x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ z = (affine_map_intertwines D.L y *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z := by
  simp only [affine_action_eq_add_double_ad, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, ad_skew_adjoint, neg_neg]
theorem complex_basis_pairing_identity (t : D.lie_subspace_compatible U y) : ∃ (k : ℕ) (b : Fin k → complex_coordinate_condition D.n ℝ), (∀ j, b j ∈ derivation_residue_set U) ∧
    DualLieFrames U (fun j => block_mem_lie_algebra_iff (-(affine_map_intertwines D.L y *ᵥ b j))) fun j => block_mem_lie_algebra_iff (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (derivation_residue_set U), ∀ x z, B x z = x.1 ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ -(affine_map_intertwines D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (scaled_mul_mem_filtration D.L ℝ * -affine_map_intertwines D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := exists_orthonormal_basis_of_pos_def B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, adjoint_pairing_transfer, scaled_pairing_comm])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact quadratic_form_neg_on_centralizer t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ derivation_residue_set U, ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ -(affine_map_intertwines D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, affine_map_intertwines D.L y *ᵥ affine_map_intertwines D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, intertwiner_mul_self (pt_mem_of_mem_chart t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, dual_frame_expansion_exists (fun j => ⟨neg_mem (affine_map_preserves_subspace t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (rational_cast_mem_real_span m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← adjoint_pairing_transfer, neg_smul, smul_neg] using
    congrArg (affine_map_intertwines D.L y *ᵥ ·) (e _ (affine_map_preserves_subspace t _ (rational_cast_mem_real_span m)))
structure IsScaledOrthogonalProjection (U : RootCorootAxioms D.n) (p k : transform_compatible D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z
  inv : scaled_mul_mem_filtration D.L ℚ * k = 1
theorem complex_column_action_formula {p k : transform_compatible D.n ℚ} (h : IsScaledOrthogonalProjection U p k) :
    DualLieFrames U (fun j => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (p *ᵥ Pi.single j 1))) fun j => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → complex_coordinate_condition D.n ℚ} {a}, ∑ j, (a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field (x' j)) • cartier_operator_of_perfect_field (x j) = cartier_operator_of_perfect_field a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [filtration_base_change ℝ, cartier_operator_of_perfect_field, dotProduct, mulVec]
  refine dual_frame_expansion_exists (fun j => ⟨rational_cast_mem_real_span (h.m _), rational_cast_mem_real_span (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [scaled_pairing_comm a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem bracket_representation_on_span {ι : Type} [Fintype ι] {R : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (complex_coordinate_condition D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (exists_integral_commutator_expansion D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (exists_integral_commutator_expansion D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [exists_integral_commutator_expansion, ad_zero_2]
  | add _ _ _ _ p q =>
    rw [exists_integral_commutator_expansion] at p q ⊢; rw [ad_add_3, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [exists_integral_commutator_expansion] at p ⊢; rw [ad_smul_of_comm_ring, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem rational_matrix_cast_injective (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (map_mod_principal (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem level_map_apply (x : complex_coordinate_condition D.n ℚ) : matrix_lattice_of_coprime_level X ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = map_mod_principal ℂ (X x) := by rw [complex_coordinates_of_rat, matrix_extension_rat_cast]
theorem representation_ad_eq_commutator (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, matrix_lattice_of_coprime_level X ℂ (exists_integral_commutator_expansion D.L ℂ x z) = matrix_lattice_of_coprime_level X ℂ x * matrix_lattice_of_coprime_level X ℂ z - matrix_lattice_of_coprime_level X ℂ z * matrix_lattice_of_coprime_level X ℂ x := bracket_representation_on_span (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← complexify_ad_mul_vec_1, real_ad_rat, level_map_apply, level_map_apply, level_map_apply, r x a z b, ← map_mod_principal_mul, ← map_mod_principal_mul]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def tot_100 (n m : ℕ) := n * (extension_test_set m * n.factorial ^ 2 * (extension_test_set n).factorial) * m.factorial
theorem adjoint_rationality_of_fixed_field (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.ultrafilter_bounded U y) (d : D.aev_100 U = U) {a : complex_coordinate_condition D.n ℝ}
    (a1 : a ∈ derivation_residue_set U) (a2 : ∀ x ∈ derivation_residue_set U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : transform_compatible D.n ℚ} (h : IsScaledOrthogonalProjection U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level X ℝ x)ᵀ * H = -(H * matrix_lattice_of_coprime_level X ℝ (affine_map_intertwines D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ tot_100 D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := complex_column_action_formula h
  have rc := representation_ad_eq_commutator r
  have exists_subst_hom_preserving_constant := lie_subspace_of_subspace t.1.2.1
  have c1 : map_mod_principal ℂ C = ∑ j, matrix_lattice_of_coprime_level X ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (p *ᵥ Pi.single j 1))) * matrix_lattice_of_coprime_level X ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, level_map_apply, ← map_mod_principal_mul]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have definable_of_reindexed_polynomials := level_map_apply (X := X)
  replace hH : ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level X ℂ (block_mem_lie_algebra_iff x))ᴴ * complexify_matrix_1 H = complexify_matrix_1 H * matrix_lattice_of_coprime_level X ℂ (block_mem_lie_algebra_iff (-(affine_map_intertwines D.L y *ᵥ x))) := fun x b => by
    rw [complex_matrix_lattice_eq_map_real, complex_matrix_lattice_eq_map_real, map_neg]
    exact (congrArg (· * _) (complexify_conj_transpose (matrix_lattice_of_coprime_level X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := pos_def_complexification hp
  generalize matrix_lattice_of_coprime_level X ℂ = R, complexify_matrix_1 H = G at rc c1 definable_of_reindexed_polynomials hH hp
  obtain ⟨l, b, evr_100, g⟩ := complex_basis_pairing_identity t.1
  have c2 : G * map_mod_principal ℂ C = ∑ j, (R (block_mem_lie_algebra_iff (b j)))ᴴ * G * R (block_mem_lie_algebra_iff (b j)) := by
    rw [c1.trans (f.ope_100 g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) scaled_pairing_comm),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (evr_100 j), mul_assoc]; rfl
  have curve_point_vanishing_of_fiber_hypotheses : ∀ v, map_mod_principal ℂ C *ᵥ v = 0 → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (block_mem_lie_algebra_iff (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (block_mem_lie_algebra_iff (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (block_mem_lie_algebra_iff (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have integer_ring_criterion_of_saturation : (map_mod_principal ℂ C)ᴴ * G = G * map_mod_principal ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have curve_point_bound_of_auxiliary_bounds : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, R z * map_mod_principal ℂ C = map_mod_principal ℂ C * R z := fun z e => by
    have := f.ope_100 f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := exists_integral_commutator_expansion D.L ℂ z) (B := fun x => -exists_integral_commutator_expansion D.L ℂ z x)
      (fun x a => ⟨exists_subst_hom_preserving_constant z e x a, neg_mem (exists_subst_hom_preserving_constant z e x a)⟩) fun a b => by rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_skew_adjoint, neg_dotProduct, scaled_pairing_comm]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : map_mod_principal ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, map_mod_principal ℂ A *ᵥ v = 0 → map_mod_principal ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    rational_matrix_cast_injective ℂ (ext_of_mulVec_single fun i => by
      rw [map_mod_principal_mul, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← map_mod_principal_mul, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := matrix_bound_of_spectral_control (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj_comp_smul_add (Module.End.eigenspace (map_mod_principal ℂ C).toLin' l)
      have q := height_bound_of_valuation_bounds p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← curve_point_bound_of_auxiliary_bounds z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := scale_dominates_trace_sum_mul fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show map_mod_principal ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact scale_dominates_mul_factorial this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (map_mod_principal ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, integer_ring_criterion_of_saturation, ← mulVec_mulVec, mulVec_mulVec v, ← map_mod_principal_mul, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem tez_100 (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => definable_of_reindexed_polynomials x ▸ curve_point_vanishing_of_fiber_hypotheses v z _ (block_mem_of_residue.2 (rational_cast_mem_real_span e))) analytic_tensor_entry, fun ψ z => ?_⟩
  rw [commute_of_mem_adjoin twm_100 (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end finite_scale_index.ClosedProjectiveEmbedding
