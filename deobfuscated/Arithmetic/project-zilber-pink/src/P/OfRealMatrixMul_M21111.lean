import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.LiftingWeightLeRelativeWeight_M99660

noncomputable section
namespace SiegelGeometry.ComplexSiegelMatrices
open Matrix Complex SiegelGeometry.SiegelMatrices
open scoped ComplexOrder
variable {g : ℕ}

theorem of_real_matrix_mul (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem to_complex_neg (A : upper_half_plane_relation g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem conj_transpose_triples_eq_transpose (τ : WittCoordinateLift g) : (derivation_to_triples (disjoint_average_norm_dist_bounds τ))ᴴ = (derivation_to_triples τ)ᵀ := by
  have h := conjugate_triples (disjoint_average_norm_dist_bounds τ)
  rw [witt_lift_involution] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem symplectic_mul_stacked_period {τ : WittCoordinateLift g} (hτ : τ.IsSymm) : J (Fin g) ℂ * stacked_period_matrix τ = -(derivation_to_triples τ)ᵀ := by
  simp [Matrix.J, stacked_period_matrix, derivation_to_triples, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem eq_of_mul_period_eq {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {X X' : upper_half_plane_relation g ℂ}
    (h₁ : X * stacked_period_matrix τ = X' * stacked_period_matrix τ) (h₂ : X * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = X' * stacked_period_matrix (disjoint_average_norm_dist_bounds τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : upper_half_plane_relation g ℂ, (2 * I) • Z = Z * stacked_period_matrix τ * ((τ.map im)⁻¹).map ofReal * derivation_to_triples (disjoint_average_norm_dist_bounds τ) -
      Z * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have h_ne_zero_373 : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ h_ne_zero_373
  simp only [key, h₁, h₂]


theorem period_transition_factorization {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) (s : WittCoordinateLift g) :
    toC (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) * stacked_period_matrix τ₀ =
      (I • (derivation_to_triples τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (siegel_transition_matrix τ₀ s) = stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) +
      stacked_period_matrix τ₀ * s.map (starRingEnd ℂ) * derivation_to_triples τ₀ := by
    rw [transition_matrix_to_complex, conjugate_period_product]
    rfl
  have h_loc_19005 : toC (siegel_transition_matrix τ₀ s) * stacked_period_matrix τ₀ =
      stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (stacked_period_matrix τ₀ * _), derivation_mul_stacked_period_matrix_eq_zero, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s), period_product_eq_twice_imaginary]
  have h_loc_7534 : toC (siegel_transition_matrix τ₀ s) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) =
      stacked_period_matrix τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s), derivation_mul_stacked_period_matrix_eq_zero, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (stacked_period_matrix τ₀ * _), matrix_difference_eq_smul_im]
  have h_loc_7458 : toC (siegel_transition_matrix τ₀ s) * toC (siegel_transition_matrix τ₀ s) * stacked_period_matrix τ₀ = stacked_period_matrix τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, h_loc_19005, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_loc_7534]
    simp only [Matrix.mul_assoc]
  have hq : toC (finite_type_of_open_fiber_point τ₀) = -(J (Fin g) ℂ * toC (complex_of_rooted_direction_system τ₀)) := by
    rw [finite_type_of_open_fiber_point, to_complex_neg, to_complex_mul, complexify_symplectic_form]
  rw [to_complex_mul, complexify_sub, to_complex_one, to_complex_mul, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h_loc_7458,
    ← Matrix.mul_one (stacked_period_matrix τ₀), Matrix.mul_assoc (stacked_period_matrix τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, complex_structure_mul_period h, Matrix.mul_smul, symplectic_mul_stacked_period h.1]
  simp

theorem period_transition_residual_identity (τ₀ D : WittCoordinateLift g) :
    ((2 : ℂ) • ((derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᴴ * D * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) + ((derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᴴ * D * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᵀ)) * stacked_period_matrix τ₀ =
      (2 : ℂ) • ((derivation_to_triples τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, conj_transpose_triples_eq_transpose, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀)), period_product_eq_twice_imaginary,
    Matrix.mul_assoc ((derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᵀ), Matrix.mul_assoc Dᵀ, derivation_mul_stacked_period_matrix_eq_zero, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem matrix_residual_factorization (W y t s : WittCoordinateLift g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem pos_def_transition_complement {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) {s : WittCoordinateLift g} (hs : s ∈ scaled_ball_mean_le_integral τ₀) :
    (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : WittCoordinateLift g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with h_arg_1973
  set H : upper_half_plane_relation g ℂ := (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᴴ * D * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) with hH
  have h_mem_687 : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← of_real_matrix_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have h_le_8393 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have h_loc_7742 : toC (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) * stacked_period_matrix τ₀ = ((2 : ℂ) • (H + Hᵀ)) * stacked_period_matrix τ₀ := by
    rw [period_transition_factorization h, hH, period_transition_residual_identity, h_arg_1973, h_le_8393, Matrix.smul_mul, Matrix.mul_assoc (derivation_to_triples τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, matrix_residual_factorization _ _ _ _ h_mem_687]
  have h_loc_1476 : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h_loc_1738 : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᴴ).map (starRingEnd ℂ) = (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := conjugate_triples (disjoint_average_norm_dist_bounds τ₀)
    rw [witt_lift_involution] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, h_loc_1476, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      conj_transpose_triples_eq_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have h_loc_21529 : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, h_loc_1738, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun h_loc_1738 i) j
    have b := congrFun (congrFun h_loc_21529 i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) h_loc_7742
    simp only [Matrix.map_mul] at this
    rwa [conjugate_complexification_eq_self, map_conj_stacked_period_matrix, hFc] at this
  have hE := eq_of_mul_period_eq h h_loc_7742 hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply complexification_injective
    rw [complexify_transpose_2, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set definable_exists_of_reindexing : power_series_order_ideal g → ℂ := fun i => (x i : ℂ) with hxc
    have h_loc_6437 : star definable_exists_of_reindexing = definable_exists_of_reindexing := by
      funext i
      simp [definable_exists_of_reindexing]
    have e1 : ((star x ⬝ᵥ (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        definable_exists_of_reindexing ⬝ᵥ (toC (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) *ᵥ definable_exists_of_reindexing) := by
      simp [definable_exists_of_reindexing, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have spe_100 : definable_exists_of_reindexing ⬝ᵥ (H *ᵥ definable_exists_of_reindexing) = star (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) *ᵥ definable_exists_of_reindexing) ⬝ᵥ (D *ᵥ (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) *ᵥ definable_exists_of_reindexing)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, h_loc_6437]
    have e2 : definable_exists_of_reindexing ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ definable_exists_of_reindexing) =
        4 * (star (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) *ᵥ definable_exists_of_reindexing) ⬝ᵥ (D *ᵥ (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) *ᵥ definable_exists_of_reindexing))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec definable_exists_of_reindexing Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ definable_exists_of_reindexing), spe_100,
        smul_eq_mul]
      ring
    have hu : derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) *ᵥ definable_exists_of_reindexing ≠ 0 := by
      intro hu0
      have hconj : derivation_to_triples τ₀ *ᵥ definable_exists_of_reindexing = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀)) definable_exists_of_reindexing i
        have hL' := conjugate_triples (disjoint_average_norm_dist_bounds τ₀)
        rw [witt_lift_involution] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ definable_exists_of_reindexing = definable_exists_of_reindexing := h_loc_6437
        rw [hx'] at this
        simpa using this.symm
      have commuting_matrix_polynomial_relation := split h
      have h0 : ((2 * I) • (1 : upper_half_plane_relation g ℂ)) *ᵥ definable_exists_of_reindexing = 0 := by
        rw [← commuting_matrix_polynomial_relation, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec definable_exists_of_reindexing _ (derivation_to_triples τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have h_loc_21567 : definable_exists_of_reindexing = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun h_loc_21567 i
      simpa [definable_exists_of_reindexing] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end SiegelGeometry.ComplexSiegelMatrices
