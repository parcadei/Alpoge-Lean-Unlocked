import P.FieldRangeLeOfRatiosGenerate_M35278

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
open finite_scale_index finite_scale_index.L Matrix Complex
open finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition (pm_mul_vec_apply projection_mul_vec_formula complex_structure_negative_projection complex_structure_mul_projection negative_eigenvector_fixed_by_projection projection_eq_self_of_eigenvector)
variable {D : IsHypersurfacePresentation} {N : ℕ}

abbrev FiniteEvaluationScheme (D : IsHypersurfacePresentation) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev BoundedProjectionData (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem shifted_commutator_sandwich_eq_zero : scaled_mul_mem_filtration D.L ℂ * (scaled_mul_mem_filtration D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit
theorem mul_106 : (scaled_mul_mem_filtration D.L ℂ)⁻¹ * scaled_mul_mem_filtration D.L ℂ = 1 := nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit
theorem mul_assoc_of_mul_eq {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem homogeneous_gradient_estimate {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem localized_indicator_weight_sub_eq {M : transform_compatible N ℝ} (h : M.PosDef) {x : complex_coordinate_condition N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : FiniteEvaluationScheme D (Fin N))
def exists_bounded_conjugate_cocharacter : FiniteEvaluationScheme D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : FiniteEvaluationScheme D (BoundedProjectionData N) := fromCols (fromCols s τ) (exists_bounded_conjugate_cocharacter s τ)
def R' : FiniteEvaluationScheme D (BoundedProjectionData N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((exists_bounded_conjugate_cocharacter s τ).submatrix id Prod.swap)
def S' : transform_compatible D.n ℂ := R s τ * ((R' s τ)ᵀ * scaled_mul_mem_filtration D.L ℂ)
variable {s τ} {z z' e : transform_compatible D.n ℂ}
theorem mul_swap_columns (M : FiniteEvaluationScheme D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem cocharacter_mul_left (h : SurjectiveParabolicLieEndomorphism D.L z) : exists_bounded_conjugate_cocharacter (z * s) (z * τ) = z * exists_bounded_conjugate_cocharacter s τ :=
  Matrix.ext fun i p => (congrFun (h.exists_integral_commutator_expansion (τᵀ p.1) (sᵀ p.2)) i).symm
theorem paired_maps_equivariant (h : SurjectiveParabolicLieEndomorphism D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, cocharacter_mul_left h, mul_swap_columns, Matrix.mul_smul, and_self]
theorem parabolic_action_intertwines (h : SurjectiveParabolicLieEndomorphism D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.scaled_mul_mem_filtration u
  simp only [S', paired_maps_equivariant h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem projection_commutes_form : eᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * e := exists_endomorphism_of_transcendence_basis fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => exists_endomorphism_of_transcendence_basis fun p q => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, a, a, c, mul_assoc]
theorem annihilator_block_relations (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * scaled_mul_mem_filtration D.L ℂ * e = 0 := by
  have m : e * exists_bounded_conjugate_cocharacter s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← homogeneous_gradient_estimate, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← projection_commutes_form c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, mul_swap_columns, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem unipotent_mul_idempotent_eq_self (frame_residual : e * D.complex_structure_intertwine D.y₀ = 0) {r : transform_compatible D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * scaled_mul_mem_filtration D.L ℂ * z = scaled_mul_mem_filtration D.L ℂ)
    (specialize_integer_variables : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : transform_compatible D.n ℂ, D.complex_structure_intertwine D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have block_witt_lift : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have bounded_complexity_polynomial_locus : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * scaled_mul_mem_filtration D.L ℂ * P = 0 := by
      have : Pᴴ * scaled_mul_mem_filtration D.L ℂ * z = Pᴴ * scaled_mul_mem_filtration D.L ℂ := by
        conv_lhs => rw [← block_witt_lift, conjTranspose_mul, bounded_complexity_polynomial_locus, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.exists_exponential_summability D.y₀).map ofReal = -(scaled_mul_mem_filtration D.L ℂ * (1 + (2 : ℂ) • D.complex_structure_intertwine D.y₀ ^ 2)) := by
      rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, complex_filtration_equals_real_image, two_smul, IsHypersurfacePresentation.exists_exponential_summability, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have definable_formula_exists_arrays : Pᴴ * ((D.exists_exponential_summability D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (localized_indicator_weight_sub_eq (x := Pᵀ j) D.mem.2 (congrFun (congrFun definable_formula_exists_arrays j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, specialize_integer_variables, one_mul, mul_one]
  have a0 : D.complex_structure_intertwine D.y₀ * e = 0 := (c _).symm.trans frame_residual
  have := st e (by rw [cm, mul_assoc_of_mul_eq a0, zero_mul]) (st _ (by rw [cm, mul_assoc_of_mul_eq cm, mul_assoc, mul_assoc_of_mul_eq a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : analytic_matrix_data.ScaledLaurentMonomialData D) {J J' : transform_compatible K.N ℂ}
def f670928 : FiniteEvaluationScheme D (Fin K.N) := (scaled_mul_mem_filtration D.L ℂ)⁻¹ * K.Aᵀ
theorem transpose_frame_mul_killing : (f670928 K)ᵀ * scaled_mul_mem_filtration D.L ℂ = K.A := by
  rw [f670928, transpose_mul, transpose_nonsing_inv, scaled_mul_mem_filtration_transpose, Matrix.mul_assoc, mul_106, Matrix.mul_one, transpose_transpose]
theorem mul_base_projection_eq : K.A * D.pm D.y₀ = K.A := by rw [← K.norm_bound_operator_action.2, mul_assoc_of_mul_eq K.norm_bound_operator_action.1, Matrix.one_mul]
theorem period_matrix_intertwining_of_weighted_pullback : (D.pm D.y₀)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * D.exi_101 D.y₀ := by
  have := congrArg transpose (analytic_matrix_data.AnalyticContinuity_5.transpose_pairing_intertwines (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, scaled_mul_mem_filtration_transpose, transpose_transpose] at this; exact this.symm
theorem transpose_mul_killing_form_identity : f670928 K * (K.Bᵀ * scaled_mul_mem_filtration D.L ℂ) = D.exi_101 D.y₀ := by
  rw [f670928, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.norm_bound_operator_action.2, period_matrix_intertwining_of_weighted_pullback, mul_assoc_of_mul_eq mul_106, Matrix.one_mul]
theorem transpose_mul_form_mul_eq_one : K.Bᵀ * scaled_mul_mem_filtration D.L ℂ * f670928 K = 1 := by
  rw [f670928, Matrix.mul_assoc, mul_assoc_of_mul_eq shifted_commutator_sandwich_eq_zero, Matrix.one_mul, ← transpose_mul, K.norm_bound_operator_action.1, transpose_one]
theorem basepoint_fixes_matrix : D.exi_101 D.y₀ * f670928 K = f670928 K := by rw [← transpose_mul_killing_form_identity K, Matrix.mul_assoc, transpose_mul_form_mul_eq_one, Matrix.mul_one]
theorem frame_image_positive_eigenvector (u : Fin K.N → ℂ) : D.complex_structure_intertwine D.y₀ *ᵥ f670928 K *ᵥ u = I • f670928 K *ᵥ u := by
  rw [← basepoint_fixes_matrix, ← mulVec_mulVec]; exact complex_structure_mul_projection D.mem _
theorem complex_structure_basis_mul_vec (u : Fin K.N → ℂ) : D.complex_structure_intertwine D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact complex_structure_negative_projection D.mem _
theorem mul_vec_eq_zero_of_complex_eigenvector {x : complex_coordinate_condition D.n ℂ} (h : D.complex_structure_intertwine D.y₀ *ᵥ D.complex_structure_intertwine D.y₀ *ᵥ x = I • D.complex_structure_intertwine D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← mul_base_projection_eq, ← mulVec_mulVec, pm_mul_vec_apply, h, sub_self, smul_zero, mulVec_zero]
theorem left_mul_block_matrix : K.A * R (f670928 K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (f670928 K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (mul_vec_eq_zero_of_complex_eigenvector K (x := f670928 K *ᵥ J j) (by
    rw [frame_image_positive_eigenvector, mulVec_smul, frame_image_positive_eigenvector])) i
  have m : K.A * exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (mul_vec_eq_zero_of_complex_eigenvector K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ f670928 K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ f670928 K *ᵥ J p.2) (ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← IsHypersurfacePresentation.complex_structure_intertwine.eq_1, complex_structure_basis_mul_vec, ad_smul_of_comm_ring, sub_mulVec, ← mulVec_mulVec, frame_image_positive_eigenvector, mulVec_smul, smul_mulVec, neg_smul, ad_neg_2,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, mul_assoc_of_mul_eq K.norm_bound_operator_action.1, Matrix.one_mul]
theorem transpose_cocharacter_entry (x : complex_coordinate_condition D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ (exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ f670928 K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, neg_dotProduct, neg_neg, scaled_pairing_comm, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← transpose_frame_mul_killing, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem diagonal_block_entry_formula : ∑ i, (exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • block_mem_lie_algebra_iff D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← mul_106, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.complex_structure_intertwine D.y₀ * D.complex_structure_intertwine D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(scaled_mul_mem_filtration D.L ℂ * (ad D.L ℂ u * (scaled_mul_mem_filtration D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← transpose_ad_mul_eq_neg_mul_ad, mul_assoc, shifted_commutator_sandwich_eq_zero, mul_one]
    have := trace_transpose (D.complex_structure_intertwine D.y₀ * D.complex_structure_intertwine D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, IsHypersurfacePresentation.complex_structure_intertwine, a, neg_mul, mul_neg, neg_neg, mul_assoc, mul_assoc_of_mul_eq mul_106, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, mul_106, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, scaled_pairing_comm, dot_killing_mul_vec_eq_trace_2]
  simp only [transpose_cocharacter_entry]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, mul_assoc_of_mul_eq j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.norm_bound_operator_action.2, IsHypersurfacePresentation.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, IsHypersurfacePresentation.complex_structure_intertwine]
  simp only [smul_eq_mul]; ring
theorem dual_block_matrix_formula : S' (f670928 K * Jᵀ) (K.B * J') = (scaled_mul_mem_filtration D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.exi_101 D.y₀) := by
  have m : scaled_mul_mem_filtration D.L ℂ * (exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J') * (((exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * scaled_mul_mem_filtration D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (scaled_mul_mem_filtration D.L ℂ * exists_bounded_conjugate_cocharacter (f670928 K * Jᵀ) (K.B * J') : FiniteEvaluationScheme D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← transpose_cocharacter_entry, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← scaled_mul_mem_filtration_transpose, ← transpose_mul, mul_swap_columns]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.norm_bound_operator_action.2]
    simp only [Matrix.mul_assoc, mul_assoc_of_mul_eq j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, mul_assoc_of_mul_eq mul_106, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_assoc_of_mul_eq t, mul_assoc_of_mul_eq j,
    Matrix.one_mul, transpose_mul_killing_form_identity, transpose_frame_mul_killing, K.norm_bound_operator_action.2]
  module
omit j

structure AdjointInvariantProjector (e Ψ : transform_compatible D.n ℂ) : Prop where
  eval_product_coeff_relation : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  frame_residual : e * D.complex_structure_intertwine D.y₀ = 0
  zero_free_polydisc_iff_ring_bifiltration : Ψ * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.exi_101 D.y₀)) = 1
structure WittCoordinateLift (e g g' : transform_compatible D.n ℂ) (J J' : transform_compatible N ℂ) : Prop where
  hm : SurjectiveParabolicLieEndomorphism D.L g
  gg : g * g' = 1
  sec_103 : J' * J = 1
  eg : e * g = e ∧ g * e = e
def configuration_permutation_subgroup (e g : transform_compatible D.n ℂ) (J J' : transform_compatible K.N ℂ) : FiniteEvaluationScheme D (BoundedProjectionData K.N ⊕ Fin D.n) := fromCols (R (g * (f670928 K * Jᵀ)) (g * (K.B * J'))) e
def stacked_coordinate_matrix (e Ψ g g' : transform_compatible D.n ℂ) (J J' : transform_compatible K.N ℂ) : Matrix (BoundedProjectionData K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (f670928 K * Jᵀ)) (g * (K.B * J')))ᵀ * scaled_mul_mem_filtration D.L ℂ * (g * Ψ * g')) e
def evaluation_pair_mem_relation : Matrix (BoundedProjectionData K.N ⊕ Fin D.n) (BoundedProjectionData K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def coordinate_degree_condition : Matrix (BoundedProjectionData K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * scaled_mul_mem_filtration D.L ℂ) 0) 0) 0
theorem coordinate_degree_identity : coordinate_degree_condition K * D.exi_101 D.y₀ = coordinate_degree_condition K := by
  simp only [coordinate_degree_condition, fromRows_mul, Matrix.zero_mul, ← transpose_mul_killing_form_identity K, mul_assoc_of_mul_eq (transpose_mul_form_mul_eq_one K), Matrix.one_mul]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.OrthogonalTripotentDecomposition
