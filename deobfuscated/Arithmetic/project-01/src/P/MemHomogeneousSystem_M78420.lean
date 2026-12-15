import P.BlockDiagonalAdjoint_M05758
import P.ExpMulExpNeg_M62028
import P.ExistsGeometricBoundOfGenerators_M57893
import P.MRingComplexityFiltration_M47911
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : IsHypersurfacePresentation} {y y' b v : complex_coordinate_condition D.n ℝ} {w ξ : complex_coordinate_condition D.n ℂ}

def complexify_coordinates (n : ℕ) : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℂ := ofRealAm.toLinearMap.compLeft _
theorem block_coordinates_eq_real (x : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff x = complexify_coordinates n x := rfl
theorem complex_structure_intertwines_adjoint (x z : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine x *ᵥ block_mem_lie_algebra_iff z = block_mem_lie_algebra_iff (ad D.L ℝ x *ᵥ z) := by rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, complexify_mul_vec_1]
theorem mem_homogeneous_system_1 (h : y ∈ D.X) : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h
theorem orbit_eq_of_mem (h : y ∈ D.X) : prime_quotient_substitution_relations D.L y = D.X := (connectedComponentIn_eq h).symm
theorem mem_fiber_iff (h : y ∈ homogeneous_system_of_integral_extension D.L) : b ∈ D.pp y ↔ subset_polynomial D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ adjoint_mul_vec_condition h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, adjoint_condition_iff.1 p, neg_neg]⟩⟩
theorem mem_positive_part_iff : b ∈ Lie.pp D.L y ↔ subset_polynomial D.L y b := by
  rw [adjoint_condition_iff, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem chart_eq_block_adjoint (h : y ∈ homogeneous_system_of_integral_extension D.L) : Lie.exists_ball_differentiable_scaled_chart D.L y = block_diagonal_adjoint D.L y := Set.ext fun b => (and_congr_left' mem_positive_part_iff).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.isolate_weight_component a m
        have := eigenvalue_pos_of_pos_def (a := 1 - a * a) (fiber_matrix_pos_def h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        eigenvalue_pos_of_pos_def (fiber_matrix_pos_def h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.isolate_weight_component a m
        have := mul_pos (l a v k d) (l _ _ (p.isolate_weight_component h k) fun q => d (by rw [← hom_200 h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem matrix_eigenvector_identity {s : ℂ} (e : D.complex_structure_intertwine y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.exi_101 y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.exi_101, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem projections_of_pos_eigenvector (e : D.complex_structure_intertwine y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.exi_101 y *ᵥ w = w :=
  ⟨by rw [(matrix_eigenvector_identity e).1, sub_self, mul_zero, zero_smul], by rw [(matrix_eigenvector_identity e).2, I_mul_I]; module⟩
theorem projection_of_neg_eigenvector (e : D.complex_structure_intertwine y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(matrix_eigenvector_identity e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem complex_structure_eigenvector (p : subset_polynomial D.L y v) : D.complex_structure_intertwine y *ᵥ (block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ v) + I • block_mem_lie_algebra_iff v) = I • (block_mem_lie_algebra_iff (ad D.L ℝ y *ᵥ v) + I • block_mem_lie_algebra_iff v) := by
  rw [mulVec_add, mulVec_smul, complex_structure_intertwines_adjoint, complex_structure_intertwines_adjoint, adjoint_condition_iff.1 p, smul_add, smul_smul, I_mul_I, block_coordinates_eq_real (-v), map_neg, block_coordinates_eq_real v]; module
theorem pairing_eigenvector_neg_imaginary (p : subset_polynomial D.L y b) : D.complex_structure_intertwine y *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y b = -I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y b := by
  rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, mulVec_add, mulVec_smul, complex_structure_intertwines_adjoint, complex_structure_intertwines_adjoint, adjoint_condition_iff.1 p, smul_add, smul_smul, neg_mul, I_mul_I, block_coordinates_eq_real (-b), map_neg,
    block_coordinates_eq_real b]
  module
theorem negated_matrix_parameter_bound (e : D.complex_structure_intertwine y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ block_mem_lie_algebra_iff y = I • ξ := by rw [ad_mul_vec_eq_neg_swap, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, ad_mul_vec_self_1, one_mulVec]; simp
theorem subset_polynomial_exp_ad {Y : complex_coordinate_condition D.n ℝ} (h : y ∈ homogeneous_system_of_integral_extension D.L) (p : subset_polynomial D.L y Y) (q : subset_polynomial D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    subset_polynomial D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [adjoint_condition_iff, ← k, ← (p.ex h).1.exists_integral_commutator_expansion, ← (p.ex h).1.exists_integral_commutator_expansion, adjoint_condition_iff.1 q, mulVec_neg]
theorem complex_block_pairing_difference (h : y ∈ homogeneous_system_of_integral_extension D.L) (m : b ∈ block_diagonal_adjoint D.L y) : D.complex_structure_intertwine (normalized_coordinate_ratio D.L y b) *ᵥ (block_mem_lie_algebra_iff (normalized_coordinate_ratio D.L y b) - (block_mem_lie_algebra_iff y + I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y b)) =
    I • (block_mem_lie_algebra_iff (normalized_coordinate_ratio D.L y b) - (block_mem_lie_algebra_iff y + I • Lie.hermitian_pairing_eq_twice_norm_sq D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := exists_normalized_orbit_representative h m
  have q := complex_structure_eigenvector (subset_polynomial_exp_ad h p m.1 k)
  have r := congrArg (complexify_coordinates _) ((cayley_transform_eq_iff m).1 (rfl : normalized_coordinate_ratio D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(block_mem_lie_algebra_iff (ad D.L ℝ (normalized_coordinate_ratio D.L y b) *ᵥ b) + I • block_mem_lie_algebra_iff b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_mul_vec_eq_neg_swap b, map_sub, map_add, map_neg] at r
  simp only [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, block_coordinates_eq_real]
  linear_combination (norm := module) r - I_mul_I • complexify_coordinates _ (ad D.L ℝ y *ᵥ b)
theorem constant_coeff_pos_of_quadratic {M : transform_compatible n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := exists_quadratic_lie_separator h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem projection_eq_zero_of_composite_eq_zero {Q G G' P : transform_compatible n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : complex_coordinate_condition n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem projection_idempotent_1 (h : y ∈ homogeneous_system_of_integral_extension D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.complex_structure_intertwine y * D.complex_structure_intertwine y ^ 2 = -D.complex_structure_intertwine y := (pow_succ' _ 2).symm.trans (ad_cube_eq_neg h)
  have a' : D.complex_structure_intertwine y ^ 2 * D.complex_structure_intertwine y = -D.complex_structure_intertwine y := (pow_succ _ 2).symm.trans (ad_cube_eq_neg h)
  have a2 : D.complex_structure_intertwine y ^ 2 * D.complex_structure_intertwine y ^ 2 = -D.complex_structure_intertwine y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.complex_structure_intertwine y
  simp only [IsHypersurfacePresentation.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.complex_structure_intertwine y ^ 2
theorem projection_transition_det_ne_zero (h : y ∈ homogeneous_system_of_integral_extension D.L) (m : b ∈ block_diagonal_adjoint D.L y) :
    (D.pm (normalized_coordinate_ratio D.L y b) * D.pm y + (1 - D.pm (normalized_coordinate_ratio D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := exists_normalized_orbit_representative h m
  have e := congrArg ofRealHom.mapMatrix (exp_neg_mul_exp (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := constant_coeff_pos_of_quadratic (p.ex h).2.2.1
  have a : D.complex_structure_intertwine (normalized_coordinate_ratio D.L y b) = _ := (ad_complexification _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.adjoint_matrix_eq (exp_neg_mul_exp _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * finite_type_of_open_fiber_point D.L y = -(finite_type_of_open_fiber_point D.L y * ad D.L ℝ y) by
    rw [finite_type_of_open_fiber_point]
    linear_combination (norm := noncomm_ring) scaled_mul_mem_filtration D.L ℝ * ad_mul_affine_map h.1 - scaled_mul_mem_filtration D.L ℝ * affine_map_mul_ad h.1 - transpose_ad_mul_eq_neg_mul_ad (L := D.L) y * affine_map_intertwines D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.complex_structure_intertwine y := (ad_complexification y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.complex_structure_intertwine y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (finite_type_of_open_fiber_point D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := projection_idempotent_1 h
  have c : D.pm (normalized_coordinate_ratio D.L y b) = G * D.pm y * G' := by
    simp only [IsHypersurfacePresentation.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.complex_structure_intertwine y * e' * D.complex_structure_intertwine y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.complex_structure_intertwine y)ᴴ ^ 2 * Q = Q * D.complex_structure_intertwine y ^ 2 := by linear_combination (norm := noncomm_ring) (D.complex_structure_intertwine y)ᴴ * s - s * D.complex_structure_intertwine y
    simp [IsHypersurfacePresentation.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have map_zeta_ratio_inv_action := projection_eq_zero_of_composite_eq_zero q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have determinant_product_equations_of_fintype := projection_eq_zero_of_composite_eq_zero q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, map_zeta_ratio_inv_action, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, map_zeta_ratio_inv_action, one_mulVec, sub_zero] at determinant_product_equations_of_fintype
  exact d determinant_product_equations_of_fintype
theorem normalized_pairing_eq (h : y ∈ homogeneous_system_of_integral_extension D.L) (m : b ∈ block_diagonal_adjoint D.L y) : D.co y (normalized_coordinate_ratio D.L y b) = Lie.hermitian_pairing_eq_twice_norm_sq D.L y b := by
  have a := (projections_of_pos_eigenvector (complex_block_pairing_difference h m)).1
  have c := (matrix_eigenvector_identity (D := D) (y := normalized_coordinate_ratio D.L y b) ((ad_mul_vec_self_1 _).trans (zero_smul ℂ _).symm)).1
  have x := projection_of_neg_eigenvector (pairing_eigenvector_neg_imaginary m.1)
  rw [IsHypersurfacePresentation.co, ← mulVec_smul, show I • _ = (D.pm (normalized_coordinate_ratio D.L y b) * D.pm y + (1 - D.pm (normalized_coordinate_ratio D.L y b)) * (1 - D.pm y)) *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (projection_transition_det_ne_zero h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (normalized_coordinate_ratio D.L y b) *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq D.L y b
theorem eventually_mem_block_adjoint (h : y ∈ homogeneous_system_of_integral_extension D.L) (m : b ∈ block_diagonal_adjoint D.L y) : {x | subset_polynomial D.L y x → x ∈ block_diagonal_adjoint D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : complex_coordinate_condition D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (finite_type_of_open_fiber_point D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (finite_type_of_open_fiber_point D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (finite_type_of_open_fiber_point D.L y)ᵀ = finite_type_of_open_fiber_point D.L y from (fiber_matrix_pos_def h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem real_part_pairing_eq_1 (y b : complex_coordinate_condition D.n ℝ) : (fun i => (Lie.hermitian_pairing_eq_twice_norm_sq D.L y b i).re) = b := funext fun i => by simp [Lie.hermitian_pairing_eq_twice_norm_sq, block_mem_lie_algebra_iff]
theorem period_uniformization_of_block_mem (h : y ∈ D.X) (m : b ∈ block_diagonal_adjoint D.L y) : D.PeriodUniformization (Lie.hermitian_pairing_eq_twice_norm_sq D.L y b) y (normalized_coordinate_ratio D.L y b) :=
  ⟨(orbit_eq_of_mem h).le ((map_mem_valuation_subring_iff (mem_homogeneous_system_1 h)).1.ge ⟨b, m, rfl⟩), by rw [negated_matrix_parameter_bound (pairing_eigenvector_neg_imaginary m.1)]; exact (projections_of_pos_eigenvector (complex_block_pairing_difference (mem_homogeneous_system_1 h) m)).2⟩
theorem lie_matrix_norm_bound : Lie.matrix_extension_property := fun _ _ h => ⟨orbit_eq_of_mem h, Submodule.ext fun _ => mem_positive_part_iff.trans (mem_fiber_iff (mem_homogeneous_system_1 h)).symm, fun _ m =>
  ⟨normalized_pairing_eq (mem_homogeneous_system_1 h) ((chart_eq_block_adjoint (mem_homogeneous_system_1 h)).le m), period_uniformization_of_block_mem h ((chart_eq_block_adjoint (mem_homogeneous_system_1 h)).le m)⟩⟩

end finite_scale_index.L
