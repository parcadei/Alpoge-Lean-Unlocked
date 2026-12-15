import Mathlib
import P.DisjointAverageNormDistBounds_M52385
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex

variable {g : ℕ}

private abbrev imaginary_part_matrix (τ : WittCoordinateLift g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev real_coordinate_matrix (τ : WittCoordinateLift g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma matrix_eq_real_add_imag (τ : WittCoordinateLift g) : complex_of_rooted_direction_system τ = fromBlocks (imaginary_part_matrix τ * (real_coordinate_matrix τ)⁻¹)
    (-(real_coordinate_matrix τ + imaginary_part_matrix τ * (real_coordinate_matrix τ)⁻¹ * imaginary_part_matrix τ)) (real_coordinate_matrix τ)⁻¹
    (-((real_coordinate_matrix τ)⁻¹ * imaginary_part_matrix τ)) := rfl

private lemma real_coordinate_det_is_unit {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : IsUnit (real_coordinate_matrix τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma symm_imaginary_and_real_parts {τ : WittCoordinateLift g} (h : τ.IsSymm) : (imaginary_part_matrix τ).IsSymm ∧ (real_coordinate_matrix τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma complex_structure_sq {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := by
  have hu := real_coordinate_det_is_unit h
  have h1 : real_coordinate_matrix τ * (real_coordinate_matrix τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (real_coordinate_matrix τ)⁻¹ * real_coordinate_matrix τ = 1 := nonsing_inv_mul _ hu
  have h_loc_21736 (M : Matrix (Fin g) (Fin g) ℝ) : real_coordinate_matrix τ * ((real_coordinate_matrix τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (real_coordinate_matrix τ)⁻¹ * (real_coordinate_matrix τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [matrix_eq_real_add_imag, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h_loc_21736, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma complex_structure_specialization {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : PlaceSpecialization (complex_of_rooted_direction_system τ) := by
  obtain ⟨hx, hy⟩ := symm_imaginary_and_real_parts h.1
  have hw : ((real_coordinate_matrix τ)⁻¹)ᵀ = (real_coordinate_matrix τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [PlaceSpecialization, matrix_eq_real_add_imag, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma coordinate_matrix_block_factorization {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : finite_type_of_open_fiber_point τ =
    (fromBlocks 1 (-imaginary_part_matrix τ) 0 1)ᵀ * fromBlocks (real_coordinate_matrix τ)⁻¹ 0 0 (real_coordinate_matrix τ) *
      fromBlocks 1 (-imaginary_part_matrix τ) 0 1 := by
  obtain ⟨hx, -⟩ := symm_imaginary_and_real_parts h.1
  rw [finite_type_of_open_fiber_point, matrix_eq_real_add_imag, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma pos_def_block_diagonal_2 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v wed_100 => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact wed_100 (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma period_metric_pos_def {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : (finite_type_of_open_fiber_point τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-imaginary_part_matrix τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [coordinate_matrix_block_factorization h, ← conjTranspose_eq_transpose_of_trivial]
  exact (pos_def_block_diagonal_2 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma period_metric_det {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : (finite_type_of_open_fiber_point τ).det = 1 := by
  rw [coordinate_matrix_block_factorization h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (real_coordinate_det_is_unit h), mul_one, one_mul, mul_one]

private lemma compatible_iff_block_eq (τ : WittCoordinateLift g) (A : upper_half_plane_relation g ℝ) :
    is_compatible_complex_structure_1 τ A ↔
      A * fromBlocks (real_coordinate_matrix τ) (imaginary_part_matrix τ) 0 1 = fromBlocks (imaginary_part_matrix τ) (-real_coordinate_matrix τ) 1 0 := by
  have twisted_real_part_cosine_bound : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have has_fderiv_at_im_of_has_deriv_at : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have ring_hom_ext_of_surjective_mod : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have h_loc_1878 : (fromRows τ (1 : WittCoordinateLift g)).map re = fromRows (imaginary_part_matrix τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have h_loc_20807 : (fromRows τ (1 : WittCoordinateLift g)).map im = fromRows (real_coordinate_matrix τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (real_coordinate_matrix τ) (imaginary_part_matrix τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (real_coordinate_matrix τ) 0) (fromRows (imaginary_part_matrix τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (imaginary_part_matrix τ) (-real_coordinate_matrix τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (imaginary_part_matrix τ) 1) (-fromRows (real_coordinate_matrix τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have h_loc_17324 : (I • fromRows τ (1 : WittCoordinateLift g)).map re = -(fromRows τ (1 : WittCoordinateLift g)).map im := by
    ext i j; simp
  have h_loc_10143 : (I • fromRows τ (1 : WittCoordinateLift g)).map im = (fromRows τ (1 : WittCoordinateLift g)).map re := by
    ext i j; simp
  rw [is_compatible_complex_structure_1, ring_hom_ext_of_surjective_mod, twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at, h_loc_17324, h_loc_10143, h_loc_1878, h_loc_20807, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma complex_structure_mul_blocks {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    complex_of_rooted_direction_system τ * fromBlocks (real_coordinate_matrix τ) (imaginary_part_matrix τ) 0 1 =
      fromBlocks (imaginary_part_matrix τ) (-real_coordinate_matrix τ) 1 0 := by
  have h2 : (real_coordinate_matrix τ)⁻¹ * real_coordinate_matrix τ = 1 := nonsing_inv_mul _ (real_coordinate_det_is_unit h)
  rw [matrix_eq_real_add_imag, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma compatible_iff_eq_complex_structure {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (A : upper_half_plane_relation g ℝ) : is_compatible_complex_structure_1 τ A ↔ A = complex_of_rooted_direction_system τ := by
  have hK : IsUnit (fromBlocks (real_coordinate_matrix τ) (imaginary_part_matrix τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact real_coordinate_det_is_unit h
  rw [compatible_iff_block_eq, ← complex_structure_mul_blocks h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma complex_structure_inj_on : Set.InjOn complex_of_rooted_direction_system (exi_130 g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [matrix_eq_real_add_imag, matrix_eq_real_add_imag, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have has_fderiv_at_im_of_has_deriv_at : real_coordinate_matrix τ₁ = real_coordinate_matrix τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (real_coordinate_det_is_unit h₁), hC,
      nonsing_inv_nonsing_inv _ (real_coordinate_det_is_unit h₂)]
  have twisted_real_part_cosine_bound : imaginary_part_matrix τ₁ = imaginary_part_matrix τ₂ := by
    have e1 : imaginary_part_matrix τ₁ = imaginary_part_matrix τ₁ * (real_coordinate_matrix τ₁)⁻¹ * real_coordinate_matrix τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (real_coordinate_det_is_unit h₁), Matrix.mul_one]
    have e2 : imaginary_part_matrix τ₂ = imaginary_part_matrix τ₂ * (real_coordinate_matrix τ₂)⁻¹ * real_coordinate_matrix τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (real_coordinate_det_is_unit h₂), Matrix.mul_one]
    rw [e1, e2, hA, has_fderiv_at_im_of_has_deriv_at]
  ext i j
  exact Complex.ext (congrFun (congrFun twisted_real_part_cosine_bound i) j) (congrFun (congrFun has_fderiv_at_im_of_has_deriv_at i) j)

private lemma continuous_on_complex_structure : ContinuousOn complex_of_rooted_direction_system (exi_130 g) := by
  have twisted_real_part_cosine_bound : Continuous (imaginary_part_matrix : WittCoordinateLift g → _) := continuous_id.matrix_map continuous_re
  have has_fderiv_at_im_of_has_deriv_at : Continuous (real_coordinate_matrix : WittCoordinateLift g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : WittCoordinateLift g => (real_coordinate_matrix τ)⁻¹) (exi_130 g) := by
    have dif_105 : ContinuousOn (fun τ : WittCoordinateLift g => ((real_coordinate_matrix τ).det)⁻¹) (exi_130 g) :=
      (has_fderiv_at_im_of_has_deriv_at.matrix_det.continuousOn).inv₀ fun τ h => (real_coordinate_det_is_unit h).ne_zero
    have := dif_105.smul (has_fderiv_at_im_of_has_deriv_at.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have h_cont_6 : Continuous ((exi_130 g).domRestrict (imaginary_part_matrix : WittCoordinateLift g → _)) :=
    twisted_real_part_cosine_bound.comp continuous_subtype_val
  have h_cont_127 : Continuous ((exi_130 g).domRestrict (real_coordinate_matrix : WittCoordinateLift g → _)) :=
    has_fderiv_at_im_of_has_deriv_at.comp continuous_subtype_val
  show Continuous fun τ : exi_130 g => fromBlocks (imaginary_part_matrix τ.1 * (real_coordinate_matrix τ.1)⁻¹)
    (-(real_coordinate_matrix τ.1 + imaginary_part_matrix τ.1 * (real_coordinate_matrix τ.1)⁻¹ * imaginary_part_matrix τ.1)) (real_coordinate_matrix τ.1)⁻¹
    (-((real_coordinate_matrix τ.1)⁻¹ * imaginary_part_matrix τ.1))
  exact Continuous.matrix_fromBlocks (h_cont_6.matrix_mul hinv)
    ((h_cont_127.add ((h_cont_6.matrix_mul hinv).matrix_mul h_cont_6)).neg) hinv (hinv.matrix_mul h_cont_6).neg

private lemma period_domain_nonempty : (exi_130 g).Nonempty := by
  refine ⟨I • (1 : WittCoordinateLift g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : WittCoordinateLift g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem coefficient_norm_estimate : coefficientNorm_1 := fun _ =>
  ⟨fun _ h => ⟨complex_structure_sq h, complex_structure_specialization h, period_metric_pos_def h, period_metric_det h, compatible_iff_eq_complex_structure h⟩,
    complex_structure_inj_on, continuous_on_complex_structure, period_domain_nonempty⟩

end SiegelGeometry
