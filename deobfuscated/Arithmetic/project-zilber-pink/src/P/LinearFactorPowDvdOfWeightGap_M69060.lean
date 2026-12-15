import P.ExistsIntegralCommutatorExpansion_M21339
import P.ExistsIntegralCommutatorExpansion_M49511
import P.PowMulMemOfSpanMulLe_M76420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition
open Matrix Complex Sym_100.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma tez_100 (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma twm_100 (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := tez_100 hs h3 hw (W x)
  have b := congrArg W (tez_100 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma analytic_tensor_entry (x : V) : W (W (W x)) = 0 := by
  have a := twm_100 hs h3 hw (W x)
  have b := congrArg W (twm_100 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma invariant_period_coefficient {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := tez_100 hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma wei_121 {x : V} (h : E x = s • x) : W x = 0 := by
  have a := invariant_period_coefficient hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma shifted_commutator_sandwich_eq_zero {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, tez_100 hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [invariant_period_coefficient hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma mul_106 {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [invariant_period_coefficient hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [wei_121 hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma dist_le_of_approximates_linear {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have spe_100 : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, spe_100] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : IntegralLieBracket n}
def real_coordinate_map (n : ℕ) : complex_coordinate_condition n ℂ →ₗ[ℝ] complex_coordinate_condition n ℝ := reLm.compLeft (Fin n)
def matrix_sublattice (n : ℕ) : complex_coordinate_condition n ℂ →ₗ[ℝ] complex_coordinate_condition n ℝ := imLm.compLeft (Fin n)
def complexify_coordinates (n : ℕ) : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma block_eq_complexify (x : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff x = complexify_coordinates n x := rfl
lemma complex_block_decomposition (ξ : complex_coordinate_condition n ℂ) : ξ = block_mem_lie_algebra_iff (real_coordinate_map n ξ) + I • block_mem_lie_algebra_iff (matrix_sublattice n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma real_part_complex_decomposition (a b : complex_coordinate_condition n ℝ) : real_coordinate_map n (block_mem_lie_algebra_iff a + I • block_mem_lie_algebra_iff b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma imaginary_part_complex_pair (a b : complex_coordinate_condition n ℝ) : matrix_sublattice n (block_mem_lie_algebra_iff a + I • block_mem_lie_algebra_iff b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma ad_of_real (y : complex_coordinate_condition n ℝ) : ad L ℂ (block_mem_lie_algebra_iff y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, block_mem_lie_algebra_iff, Matrix.sum_apply]
lemma ad_mul_vec_block (y x : complex_coordinate_condition n ℝ) : ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ block_mem_lie_algebra_iff x = block_mem_lie_algebra_iff (ad L ℝ y *ᵥ x) := by
  rw [ad_of_real]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma mem_of_coordinate_extension {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) (x : complex_coordinate_condition n ℂ) :
    ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ x = -(ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_of_real, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : complex_coordinate_condition n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : complex_coordinate_condition n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (ad_mul_vec_eq_commutator (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [ad_eq_structure_matrix, map_smul, smul_mulVec, ← ad_eq_structure_matrix] at this
  rw [this, add_sub_cancel]
lemma mem_pp_iff {J b : complex_coordinate_condition n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma hermitian_vector_neg_eigenvalue {J b : complex_coordinate_condition n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq L J b = -I • Lie.hermitian_pairing_eq_twice_norm_sq L J b := by
  rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, mulVec_add, mulVec_smul, ad_mul_vec_block, ad_mul_vec_block, mem_pp_iff.1 h, block_eq_complexify (-b), map_neg, ← block_eq_complexify]
  linear_combination (norm := module) I_mul_I • block_mem_lie_algebra_iff (ad L ℝ J *ᵥ b)
lemma exists_positive_component_lift {J : complex_coordinate_condition n ℝ} {ξ : complex_coordinate_condition n ℂ} (h : ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ ξ = -I • ξ) :
    real_coordinate_map n ξ ∈ Lie.pp L J ∧ Lie.hermitian_pairing_eq_twice_norm_sq L J (real_coordinate_map n ξ) = ξ := by
  have e : block_mem_lie_algebra_iff (ad L ℝ J *ᵥ real_coordinate_map n ξ) + I • block_mem_lie_algebra_iff (ad L ℝ J *ᵥ matrix_sublattice n ξ) = block_mem_lie_algebra_iff (matrix_sublattice n ξ) + I • block_mem_lie_algebra_iff (-real_coordinate_map n ξ) := by
    rw [← ad_mul_vec_block, ← ad_mul_vec_block, ← mulVec_smul, ← mulVec_add, ← complex_block_decomposition, h, block_eq_complexify (-_), map_neg, ← block_eq_complexify]
    conv_lhs => rw [complex_block_decomposition ξ]
    linear_combination (norm := module) -(I_mul_I • block_mem_lie_algebra_iff (matrix_sublattice n ξ))
  have a := congrArg (real_coordinate_map n) e
  have b := congrArg (matrix_sublattice n) e
  rw [real_part_complex_decomposition, real_part_complex_decomposition] at a
  rw [imaginary_part_complex_pair, imaginary_part_complex_pair] at b
  exact ⟨mem_pp_iff.2 (by rw [a, b]), by rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, a, ← complex_block_decomposition]⟩
lemma involution_anticommutes_ad {J b : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  dist_le_of_approximates_linear blo_104.1 (by rw [← ad_mul_vec_eq_commutator, ← ad_mul_vec_eq_commutator, mem_pp_iff.1 h, ad_eq_structure_matrix, map_neg, ← ad_eq_structure_matrix])
lemma sym {J b : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.finite_type_of_open_fiber_point L J = Lie.finite_type_of_open_fiber_point L J * ad L ℝ b := by
  rw [Lie.finite_type_of_open_fiber_point, mul_neg, neg_mul, mul_assoc, involution_anticommutes_ad blo_104 h, ← mul_assoc, eq_neg_of_add_eq_zero_left (ad_skew_adjoint_1 b), neg_mul, mul_neg,
    mul_assoc]
lemma exists_adjoin_coeffs_of_valuation_cover {J b : complex_coordinate_condition n ℝ} (h : b ∈ Lie.exists_ball_differentiable_scaled_chart L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : IsHypersurfacePresentation}
lemma mem_homogeneous_system_of_mem_domain {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
lemma base_point_mem_1 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma admissible_of_mem_level {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : real_matrix_condition D.L D.y₀ γ :=
  (Subgroup.closure_le (Sym_100.determinant_product_equations.relation_height_data D.L D.y₀)).2 (fun _ h => h.1) h
lemma matrix_action_mem_of_maps_le {γ : matrix_transformation_group D.n} (h : real_matrix_condition D.L D.y₀ γ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma pm_mul_vec_apply (y : complex_coordinate_condition D.n ℝ) (x : complex_coordinate_condition D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine y *ᵥ x - D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ x) := by
  rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma projection_mul_vec_formula (y : complex_coordinate_condition D.n ℝ) (x : complex_coordinate_condition D.n ℂ) : D.exi_101 y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.complex_structure_intertwine y *ᵥ x + D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ x)) := by
  rw [IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : complex_coordinate_condition D.n ℝ}
lemma complex_structure_negative_projection (h : y ∈ homogeneous_system_of_integral_extension D.L) (x : complex_coordinate_condition D.n ℂ) : D.complex_structure_intertwine y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [pm_mul_vec_apply, mulVec_smul, mulVec_sub, mulVec_smul, show D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ x = -(D.complex_structure_intertwine y *ᵥ x) from mem_of_coordinate_extension h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.complex_structure_intertwine y *ᵥ x
lemma complex_structure_mul_projection (h : y ∈ homogeneous_system_of_integral_extension D.L) (x : complex_coordinate_condition D.n ℂ) : D.complex_structure_intertwine y *ᵥ D.exi_101 y *ᵥ x = I • D.exi_101 y *ᵥ x := by
  rw [projection_mul_vec_formula, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ x = -(D.complex_structure_intertwine y *ᵥ x) from mem_of_coordinate_extension h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.complex_structure_intertwine y *ᵥ x
lemma negative_eigenvector_fixed_by_projection {x : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [pm_mul_vec_apply, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma projection_eq_self_of_eigenvector {x : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ x = I • x) : D.exi_101 y *ᵥ x = x := by
  rw [projection_mul_vec_formula, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma annihilator_idempotent (h : y ∈ homogeneous_system_of_integral_extension D.L) : D.exi_101 y * D.exi_101 y = D.exi_101 y := exists_endomorphism_of_transcendence_basis fun u v => by rw [← mulVec_mulVec, projection_eq_self_of_eigenvector (complex_structure_mul_projection h v)]
lemma local_polynomial : -I * -I = -1 := by simp
lemma e_neg_mul_of_eigenvector (h : y ∈ homogeneous_system_of_integral_extension D.L) {ξ : complex_coordinate_condition D.n ℂ} (e : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (analytic_tensor_entry (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) local_polynomial (mem_of_coordinate_extension h) (shift e) v)
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, ad_eq_structure_matrix (-ξ), map_neg, ← ad_eq_structure_matrix]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
include hc ce
lemma exists_bounded_integral_realization (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.exists_ball_differentiable_scaled_chart D.L y₁, y = Lie.projective_residue_value D.L y₁ b ∧ D.co y₁ y = Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (mem_homogeneous_system_of_mem_domain h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.complex_structure_intertwine y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.complex_structure_intertwine y *ᵥ (block_mem_lie_algebra_iff y - (block_mem_lie_algebra_iff y₁ + I • D.co y₁ y)) = I • (block_mem_lie_algebra_iff y - (block_mem_lie_algebra_iff y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := exists_bounded_integral_realization hc ce h₁ h
  have a : D.complex_structure_intertwine y₁ *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b = -I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b := hermitian_vector_neg_eigenvalue hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b) *ᵥ block_mem_lie_algebra_iff y₁ = I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b := by
    rw [ad_mul_vec_eq_neg_swap, hermitian_vector_neg_eigenvalue hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b) *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y₁ b = 0 :=
    wei_121 (E := (D.complex_structure_intertwine y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h₁)) (shift a) a
  rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact complex_structure_mul_projection (mem_homogeneous_system_of_mem_domain h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : complex_coordinate_condition D.n ℂ} (a : D.complex_structure_intertwine y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    wei_121 (E := (D.complex_structure_intertwine y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) local_polynomial (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h₁)) (shift r1) a
  rw [pm_mul_vec_apply] at b
  refine mul_106 (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_structure_matrix, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← ad_eq_structure_matrix,
    ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, z, show ad D.L ℂ (block_mem_lie_algebra_iff y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem interpolation_bound_of_height (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, negative_eigenvector_fixed_by_projection (complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h) x) a)
end

end finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition
