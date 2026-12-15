import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
import P.FinrankLeSumLocalContributions_M40600

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)

theorem of_real_mul_vec {n : ℕ} (A : transform_compatible n ℝ) (z : complex_coordinate_condition n ℝ) : A.map ofReal *ᵥ block_mem_lie_algebra_iff z = block_mem_lie_algebra_iff (A *ᵥ z) := by
  ext i
  simp [block_mem_lie_algebra_iff, Matrix.mulVec, dotProduct]

theorem complex_structure_eq_map_ad (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.complex_structure_intertwine y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [IsHypersurfacePresentation.complex_structure_intertwine, ad, block_mem_lie_algebra_iff, Matrix.sum_apply]

theorem ad_zero (D : IsHypersurfacePresentation) : ad D.L ℝ (0 : complex_coordinate_condition D.n ℝ) = 0 := by
  simp [ad]

theorem fixed_vector_criterion_of_intertwining (D : IsHypersurfacePresentation) (t : transform_compatible D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (h_loc_18247 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : complex_coordinate_condition D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : complex_coordinate_condition D.n ℝ) (wed_100 : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [h_loc_18247] at this
  rw [IsHypersurfacePresentation.pp, LinearMap.mem_range] at wed_100
  obtain ⟨w, hw⟩ := wed_100
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have harnack_imaginary_part : D.complex_structure_intertwine D.y₀ *ᵥ block_mem_lie_algebra_iff v = block_mem_lie_algebra_iff u := by rw [complex_structure_eq_map_ad, of_real_mul_vec]
  have polynomial_differentiation : D.complex_structure_intertwine D.y₀ *ᵥ block_mem_lie_algebra_iff u = -block_mem_lie_algebra_iff v := by
    rw [complex_structure_eq_map_ad, of_real_mul_vec, hAv]
    ext i
    simp [block_mem_lie_algebra_iff]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : complex_coordinate_condition D.n ℂ := (2 : ℂ)⁻¹ • (I • block_mem_lie_algebra_iff u + block_mem_lie_algebra_iff v) with hξ
  have h_loc_21 : D.complex_structure_intertwine D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • block_mem_lie_algebra_iff v) + block_mem_lie_algebra_iff u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, harnack_imaginary_part, polynomial_differentiation]
    simp
  have h_loc_22821 : D.complex_structure_intertwine D.y₀ *ᵥ (D.complex_structure_intertwine D.y₀ *ᵥ ξ) = -ξ := by
    rw [h_loc_21, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, harnack_imaginary_part, polynomial_differentiation, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have projection_intertwines_matrix : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [IsHypersurfacePresentation.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      h_loc_22821, h_loc_21]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * block_mem_lie_algebra_iff v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, of_real_mul_vec, of_real_mul_vec, htu, htv]
  have hz := h0 ξ projection_intertwines_matrix hT
  ext i
  have hi := congrFun hz i
  simp [hξ, block_mem_lie_algebra_iff] at hi
  have twisted_real_part_cosine_bound := congrArg Complex.re hi
  simpa using twisted_real_part_cosine_bound

theorem quadratic_form_change_of_basis {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : transform_compatible n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem invariant_subspace_rigidity_of_involution (D : IsHypersurfacePresentation) (t P : transform_compatible D.n ℝ) (hI : PositiveTraceInvolution D t D.y₀)
    (hW : ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ) (χ : (Fin 0 → ℂ) → complex_coordinate_condition D.n ℝ)
    (hch : ScaledLaurentMonomialData c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * scaled_mul_mem_filtration D.L ℝ * B = 0) (hA : ∃ A : transform_compatible j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : complex_coordinate_condition D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.mem_adjoin_iff_exists_preimage ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v wed_100 htv =>
    fixed_vector_criterion_of_intertwining D t hI.1.1.2 hI.2.2.1 h0 v wed_100 htv
  obtain ⟨A, hA⟩ := hA
  have h_le_6269 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, quadratic_form_change_of_basis, hB]
      simp
    · intro v wed_100 htv
      rw [hfix v wed_100 htv, ad_zero, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [h_le_6269] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem involution_of_no_invariant_isotropic_subspace (D : IsHypersurfacePresentation) (t P : transform_compatible D.n ℝ) (hI : PositiveTraceInvolution D t D.y₀)
    (hW : ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] complex_coordinate_condition D.n ℂ) (χ : (Fin d → ℂ) → complex_coordinate_condition D.n ℝ)
    (hch : ScaledLaurentMonomialData c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * scaled_mul_mem_filtration D.L ℝ * B = 0) (hA : ∃ A : transform_compatible j ℝ, P * B = B * A) (h_loc_24806 : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (invariant_subspace_rigidity_of_involution D t P hI hW hP c β χ hch j B hB hA) h_loc_24806
  · exact hd


theorem bilinear_form_pullback {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : transform_compatible n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem trace_cast_structure_matrix_mul (D : IsHypersurfacePresentation) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem pairing_eq_trace_ad_mul (D : IsHypersurfacePresentation) (x y : complex_coordinate_condition D.n ℝ) :
    x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, trace_cast_structure_matrix_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, scaled_mul_mem_filtration, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem preserves_scaled_bilinear_form (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℝ) (hg : N.ProductFieldAutomorphism D g) : gᵀ * scaled_mul_mem_filtration D.L ℝ * g = scaled_mul_mem_filtration D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have eventually_det_norm_controls_sum : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have complex_function_pairing : ∀ x y, x ⬝ᵥ ((gᵀ * scaled_mul_mem_filtration D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ *ᵥ y) := by
    intro x y
    rw [← bilinear_form_pullback, pairing_eq_trace_ad_mul, pairing_eq_trace_ad_mul, eventually_det_norm_controls_sum, eventually_det_norm_controls_sum]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := complex_function_pairing (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem matrix_congruence_of_automorphism (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℝ) (hg : N.ProductFieldAutomorphism D g) (y : complex_coordinate_condition D.n ℝ) :
    gᵀ * D.exists_exponential_summability (g *ᵥ y) * g = D.exists_exponential_summability y := by
  have hk := preserves_scaled_bilinear_form D g hg
  have eventually_det_norm_controls_sum : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [eventually_det_norm_controls_sum]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [eventually_det_norm_controls_sum]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [IsHypersurfacePresentation.exists_exponential_summability, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem squared_derivation_estimate (hG : adjoint_span_continuation_condition) (D : IsHypersurfacePresentation) (x : complex_coordinate_condition D.n ℝ) (hx : x ∈ D.X) (hx' : N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability D.y₀) B ^ 2 ≤ g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability x) B * g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability (N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x)) B ∧
    (g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability x) B * g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability (N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x)) B ≤ g_of_lefschetz_and_symmetric_operators (D.exists_exponential_summability D.y₀) B ^ 2 →
      ∃ A : transform_compatible j ℝ, (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ homogeneous_system_of_integral_extension D.L := D.mem
  have hxp : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx
  have h_loc_19688 : N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx'
  have analytic_condition_12 : (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x) * (L.affine_map_intertwines D.L x * L.affine_map_intertwines D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.affine_map_intertwines D.L x) (L.affine_map_intertwines D.L x), L.intertwiner_mul_self hxp.1, one_mul, L.intertwiner_mul_self hy.1]
  have hinv : (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x)⁻¹ = L.affine_map_intertwines D.L x * L.affine_map_intertwines D.L D.y₀ := Matrix.inv_eq_right_inv analytic_condition_12
  have h1 : D.exists_exponential_summability D.y₀ * (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x) = D.exists_exponential_summability x := by
    have q := analytic_matrix_data.MatrixTopology.eventually_bounded_family_relation_of_mem_adjoin (L := D.L) (x := x) (y := D.y₀) hxp
    show L.finite_type_of_open_fiber_point D.L D.y₀ * (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x) = L.finite_type_of_open_fiber_point D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.affine_map_intertwines D.L D.y₀) (L.affine_map_intertwines D.L D.y₀), L.intertwiner_mul_self hy.1, one_mul, L.intertwiner_mul_self hxp.1, mul_one]
  have htx : L.affine_map_intertwines D.L (L.affine_map_intertwines D.L D.y₀ *ᵥ x) = L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x * L.affine_map_intertwines D.L D.y₀ :=
    L.SurjectiveParabolicLieEndomorphism.affine_map_intertwines (L.parabolic_lie_automorphism_affine hy.1) (L.intertwiner_mul_self hy.1)
  have h2 : D.exists_exponential_summability D.y₀ * (L.affine_map_intertwines D.L x * L.affine_map_intertwines D.L D.y₀) = D.exists_exponential_summability (N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x) := by
    have q := analytic_matrix_data.MatrixTopology.eventually_bounded_family_relation_of_mem_adjoin (L := D.L) (x := N.exists_rational_intertwiner_of_weight_vanishing D D.y₀ *ᵥ x) (y := D.y₀) h_loc_19688
    show L.finite_type_of_open_fiber_point D.L D.y₀ * (L.affine_map_intertwines D.L x * L.affine_map_intertwines D.L D.y₀) = L.finite_type_of_open_fiber_point D.L (L.affine_map_intertwines D.L D.y₀ *ᵥ x)
    have q' : L.finite_type_of_open_fiber_point D.L (L.affine_map_intertwines D.L D.y₀ *ᵥ x) * (L.affine_map_intertwines D.L (L.affine_map_intertwines D.L D.y₀ *ᵥ x) * L.affine_map_intertwines D.L D.y₀) =
      L.finite_type_of_open_fiber_point D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.affine_map_intertwines D.L D.y₀) (L.affine_map_intertwines D.L D.y₀), L.intertwiner_mul_self hy.1, one_mul,
      ← mul_assoc (L.affine_map_intertwines D.L x) (L.affine_map_intertwines D.L x), L.intertwiner_mul_self hxp.1, one_mul, L.intertwiner_mul_self hy.1, mul_one]
  have hQ : (D.exists_exponential_summability D.y₀).PosDef := hy.2
  have h_lt_508 : (D.exists_exponential_summability D.y₀ * (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.exists_exponential_summability D.y₀) (L.affine_map_intertwines D.L D.y₀ * L.affine_map_intertwines D.L x) B hQ h_lt_508 hB
  rw [hinv, h1, h2] at g
  exact g

end finite_scale_index.polynomial_differentiation_condition_1
