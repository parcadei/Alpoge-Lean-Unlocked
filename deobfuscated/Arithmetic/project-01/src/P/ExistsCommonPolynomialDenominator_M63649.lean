import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex
open scoped ComplexOrder

variable {g : ℕ}

private def auxiliary_variable_polynomial_transform (a : upper_half_plane_relation g ℂ) (τ : WittCoordinateLift g) : WittCoordinateLift g := a.toBlocks₁₁ * τ + a.toBlocks₁₂

private def exists_common_polynomial_denominator (a : upper_half_plane_relation g ℂ) (τ : WittCoordinateLift g) : WittCoordinateLift g := a.toBlocks₂₁ * τ + a.toBlocks₂₂

private def upper_half_plane_relation_condition (a : upper_half_plane_relation g ℂ) : Prop :=
  a ∈ symplecticGroup (Fin g) ℂ ∧ a.map (starRingEnd ℂ) = a

private theorem map_matrix_symplectic_form {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

private theorem map_mem_symplectic_group_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {a : upper_half_plane_relation g R} (h : a ∈ symplecticGroup (Fin g) R) : a.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  have := congrArg (fun M => M.map f) h
  simpa [Matrix.map_mul, transpose_map, map_matrix_symplectic_form] using this

private theorem complex_symplectic_of_rational {α : upper_half_plane_relation g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) :
    upper_half_plane_relation_condition (α.map (Rat.cast : ℚ → ℂ)) := by
  refine ⟨map_mem_symplectic_group_1 (Rat.castHom ℂ) h, ?_⟩
  ext i j
  simp

private theorem group_ring_condition_of_germ_bound (γ : GermExpressionBound g) : upper_half_plane_relation_condition (γ.1.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨map_mem_symplectic_group_1 (Int.castRingHom ℂ) γ.2, ?_⟩
  ext i j
  simp

private theorem symplectic_block_identities {R : Type} [CommRing R] {a : upper_half_plane_relation g R}
    (h : a ∈ symplecticGroup (Fin g) R) :
    a.toBlocks₂₁ᵀ * a.toBlocks₁₁ - a.toBlocks₁₁ᵀ * a.toBlocks₂₁ = 0 ∧
    a.toBlocks₂₁ᵀ * a.toBlocks₁₂ - a.toBlocks₁₁ᵀ * a.toBlocks₂₂ = -1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₁ - a.toBlocks₁₂ᵀ * a.toBlocks₂₁ = 1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₂ - a.toBlocks₁₂ᵀ * a.toBlocks₂₂ = 0 := by
  rw [SymplecticGroup.mem_iff'] at h
  rw [← fromBlocks_toBlocks a] at h
  simp only [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

private theorem symplectic_fraction_identity {A B C D τ X : WittCoordinateLift g} (h₁ : Cᵀ * A - Aᵀ * C = 0)
    (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1) (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) = τ - X := by
  have e : (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) =
      X * (Cᵀ * A - Aᵀ * C) * τ + X * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem transpose_transform_mul_denominator {a : upper_half_plane_relation g ℂ} (ha : a ∈ symplecticGroup (Fin g) ℂ) {τ : WittCoordinateLift g}
    (hτ : τ.IsSymm) : (exists_common_polynomial_denominator a τ)ᵀ * auxiliary_variable_polynomial_transform a τ = (auxiliary_variable_polynomial_transform a τ)ᵀ * exists_common_polynomial_denominator a τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_block_identities ha
  have e := symplectic_fraction_identity (X := τ) (τ := τ) h₁ h₂ h₃ h₄
  rw [sub_self, sub_eq_zero] at e
  have hT : τᵀ = τ := hτ
  simp only [exists_common_polynomial_denominator, auxiliary_variable_polynomial_transform, transpose_add, transpose_mul, hT]
  exact e

private theorem conj_transpose_eq_transpose_of_real_1 {m n : Type} {M : Matrix m n ℂ}
    (h : M.map (starRingEnd ℂ) = M) : Mᴴ = Mᵀ := by
  ext i j
  simpa using congrFun (congrFun h j) i

private theorem adjoint_denominator_identity {a : upper_half_plane_relation g ℂ} (ha : upper_half_plane_relation_condition a) (τ : WittCoordinateLift g) :
    (exists_common_polynomial_denominator a τ)ᴴ * auxiliary_variable_polynomial_transform a τ - (auxiliary_variable_polynomial_transform a τ)ᴴ * exists_common_polynomial_denominator a τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_block_identities ha.1
  have hb : ∀ M : WittCoordinateLift g, (M = a.toBlocks₁₁ ∨ M = a.toBlocks₁₂ ∨ M = a.toBlocks₂₁ ∨
      M = a.toBlocks₂₂) → Mᴴ = Mᵀ := by
    intro M hM
    apply conj_transpose_eq_transpose_of_real_1
    rcases hM with rfl | rfl | rfl | rfl <;> (conv_rhs => rw [← ha.2]) <;> rfl
  simp only [exists_common_polynomial_denominator, auxiliary_variable_polynomial_transform, conjTranspose_add, conjTranspose_mul, hb _ (Or.inl rfl),
    hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr (Or.inl rfl))),
    hb _ (Or.inr (Or.inr (Or.inr rfl)))]
  exact symplectic_fraction_identity h₁ h₂ h₃ h₄

private theorem sub_conj_transpose_of_symmetric {τ : WittCoordinateLift g} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  have e : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp [conjTranspose_apply, e, Complex.ext_iff]
  ring

private theorem complex_quadratic_form_of_real (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ (Y.map ofReal *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

private theorem hermitian_form_eq_real_add_imag (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.IsHermitian)
    (v : Fin g → ℂ) : star v ⬝ᵥ (Y.map ofReal *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, Y i j = Y j i := fun i j => by simpa using congrFun (congrFun hY j) i
  apply Complex.ext
  · simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, mul_im, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, RCLike.star_def, Complex.im_sum]
    simp only [Finset.sum_add_distrib, zero_mul, sub_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun x y => (v x).im * (Y x y * (v y).re)), add_neg_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
    ring

private theorem pos_def_of_complexification {Y : Matrix (Fin g) (Fin g) ℝ} (h : (Y.map ofReal).PosDef) :
    Y.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simpa [conjTranspose_apply] using this
  · have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; simpa using congrFun h0 i
    have := h.dotProduct_mulVec_pos hx'
    rw [complex_quadratic_form_of_real] at this
    simpa using (Complex.zero_lt_real.mp this)

private theorem pos_def_map_of_real {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    (Y.map ofReal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (h.1.map _ fun r => by simp) fun v wed_100 => ?_
  rw [hermitian_form_eq_real_add_imag Y h.1 v]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (h.dotProduct_mulVec_pos hx).le
  apply Complex.zero_lt_real.mpr
  by_cases ha : (fun i => (v i).re) = 0
  · have hb : (fun i => (v i).im) ≠ 0 := by
      intro hb; apply wed_100; funext i
      exact Complex.ext (by simpa using congrFun ha i) (by simpa using congrFun hb i)
    have := h.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).re]
  · have := h.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).im]

private theorem common_denominator_det_ne_zero {a : upper_half_plane_relation g ℂ} (ha : upper_half_plane_relation_condition a) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    (exists_common_polynomial_denominator a τ).det ≠ 0 := by
  intro h0
  obtain ⟨v, wed_100, h_loc_24619⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hpos := (pos_def_map_of_real hτ.2).dotProduct_mulVec_pos wed_100
  have e := adjoint_denominator_identity ha τ
  rw [sub_conj_transpose_of_symmetric hτ.1] at e
  have h : star v ⬝ᵥ (((exists_common_polynomial_denominator a τ)ᴴ * auxiliary_variable_polynomial_transform a τ - (auxiliary_variable_polynomial_transform a τ)ᴴ * exists_common_polynomial_denominator a τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_loc_24619, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, h_loc_24619, star_zero, zero_dotProduct]
  rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [Complex.ext_iff] at h
  · exact hpos.ne' h

private theorem fractional_action_mem_domain {a : upper_half_plane_relation g ℂ} (ha : upper_half_plane_relation_condition a) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹ ∈ exi_130 g := by
  set P := auxiliary_variable_polynomial_transform a τ with hP
  set M := exists_common_polynomial_denominator a τ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (common_denominator_det_ne_zero ha hτ)
  have h_loc_10984 : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  have hsym : (P * M⁻¹).IsSymm := by
    have e := transpose_transform_mul_denominator ha.1 hτ.1
    show (P * M⁻¹)ᵀ = P * M⁻¹
    calc (P * M⁻¹)ᵀ = (M⁻¹)ᵀ * (Pᵀ * M) * M⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_loc_10984, mul_one]
      _ = (M⁻¹)ᵀ * (Mᵀ * P) * M⁻¹ := by rw [e]
      _ = (M * M⁻¹)ᵀ * P * M⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P * M⁻¹ := by rw [h_loc_10984, transpose_one, Matrix.one_mul]
  refine ⟨hsym, pos_def_of_complexification ?_⟩
  have hIm : ((P * M⁻¹).map im).map ofReal = (M⁻¹)ᴴ * (τ.map im).map ofReal * M⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h_loc_10984, conjTranspose_one]
    rw [← sub_conj_transpose_of_symmetric hsym, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← sub_conj_transpose_of_symmetric hτ.1, ← adjoint_denominator_identity ha τ, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMM', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← hP, ← hM, h_loc_10984, Matrix.mul_one]
  rw [hIm]
  exact (pos_def_map_of_real hτ.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ hu)))

private theorem block_matrix_mul_entries (b a : upper_half_plane_relation g ℂ) :
    (b * a).toBlocks₁₁ = b.toBlocks₁₁ * a.toBlocks₁₁ + b.toBlocks₁₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₁₂ = b.toBlocks₁₁ * a.toBlocks₁₂ + b.toBlocks₁₂ * a.toBlocks₂₂ ∧
    (b * a).toBlocks₂₁ = b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₂₂ = b.toBlocks₂₁ * a.toBlocks₁₂ + b.toBlocks₂₂ * a.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

private theorem fractional_action_mul_denominator (b a : upper_half_plane_relation g ℂ) (τ : WittCoordinateLift g) (hu : IsUnit (exists_common_polynomial_denominator a τ).det) :
    auxiliary_variable_polynomial_transform (b * a) τ = auxiliary_variable_polynomial_transform b (auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹) * exists_common_polynomial_denominator a τ ∧
    exists_common_polynomial_denominator (b * a) τ = exists_common_polynomial_denominator b (auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹) * exists_common_polynomial_denominator a τ := by
  have h := nonsing_inv_mul (exists_common_polynomial_denominator a τ) hu
  obtain ⟨h_arg_10320, e₁₂, h_arg_7133, h_arg_10503⟩ := block_matrix_mul_entries b a
  simp only [auxiliary_variable_polynomial_transform, exists_common_polynomial_denominator] at h ⊢
  rw [h_arg_10320, e₁₂, h_arg_7133, h_arg_10503]
  constructor <;>
  · simp only [add_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    noncomm_ring

private theorem fractional_transform_comp (b a : upper_half_plane_relation g ℂ) (τ : WittCoordinateLift g) (hu : IsUnit (exists_common_polynomial_denominator a τ).det) :
    auxiliary_variable_polynomial_transform (b * a) τ * (exists_common_polynomial_denominator (b * a) τ)⁻¹ =
      auxiliary_variable_polynomial_transform b (auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹) * (exists_common_polynomial_denominator b (auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := fractional_action_mul_denominator b a τ hu
  rw [h₁, h₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (exists_common_polynomial_denominator a τ),
    mul_nonsing_inv _ hu, Matrix.one_mul]

private theorem coordinate_lift_mul_inverse_denominator (a : upper_half_plane_relation g ℂ) (τ : WittCoordinateLift g) (hu : IsUnit (exists_common_polynomial_denominator a τ).det) :
    fromRows (auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹) (1 : WittCoordinateLift g) = a * fromRows τ (1 : WittCoordinateLift g) * (exists_common_polynomial_denominator a τ)⁻¹ := by
  have e : a * fromRows τ (1 : WittCoordinateLift g) = fromRows (auxiliary_variable_polynomial_transform a τ) (exists_common_polynomial_denominator a τ) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    rw [fromBlocks_mul_fromRows]
    simp [auxiliary_variable_polynomial_transform, exists_common_polynomial_denominator]
  rw [e, fromRows_mul, mul_nonsing_inv _ hu]

private theorem period_operator_conjugation (coefficient_norm_4 : coefficientNorm_1) {α : upper_half_plane_relation g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) : complex_of_rooted_direction_system (upper_half_plane_action α τ) = toR α * complex_of_rooted_direction_system τ * (toR α)⁻¹ := by
  set a := α.map (Rat.cast : ℚ → ℂ)
  have ha := complex_symplectic_of_rational hα
  have hu : IsUnit (exists_common_polynomial_denominator a τ).det := isUnit_iff_ne_zero.mpr (common_denominator_det_ne_zero ha hτ)
  have hτ' : upper_half_plane_action α τ ∈ exi_130 g := fractional_action_mem_domain ha hτ
  have hR : toR α ∈ symplecticGroup (Fin g) ℝ := map_mem_symplectic_group_1 (Rat.castHom ℝ) hα
  have h_loc_9932 : (toR α).map ofReal = a := by ext i j; simp [toR, a]
  have hmul : ∀ M N : upper_half_plane_relation g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  have h_loc_17653 : ((toR α)⁻¹).map ofReal = a⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← h_loc_9932, ← hmul, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hR)]
    simp
  have idempotent_1 : a⁻¹ * a = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det ha.1)
  have hcx : is_compatible_complex_structure_1 τ (complex_of_rooted_direction_system τ) := (((coefficient_norm_4 g).1 τ hτ).2.2.2.2 (complex_of_rooted_direction_system τ)).mpr rfl
  refine ((((coefficient_norm_4 g).1 _ hτ').2.2.2.2 _).mp ?_).symm
  show (toR α * complex_of_rooted_direction_system τ * (toR α)⁻¹).map ofReal * fromRows (upper_half_plane_action α τ) (1 : WittCoordinateLift g) =
    I • fromRows (upper_half_plane_action α τ) (1 : WittCoordinateLift g)
  have height_bihomogeneous_le : fromRows (upper_half_plane_action α τ) (1 : WittCoordinateLift g) = a * fromRows τ (1 : WittCoordinateLift g) * (exists_common_polynomial_denominator a τ)⁻¹ :=
    coordinate_lift_mul_inverse_denominator a τ hu
  rw [hmul, hmul, h_loc_9932, h_loc_17653, height_bihomogeneous_le]
  calc a * (complex_of_rooted_direction_system τ).map ofReal * a⁻¹ * (a * fromRows τ (1 : WittCoordinateLift g) * (exists_common_polynomial_denominator a τ)⁻¹)
      = a * ((complex_of_rooted_direction_system τ).map ofReal * fromRows τ (1 : WittCoordinateLift g)) * (exists_common_polynomial_denominator a τ)⁻¹ := by
        rw [show ∀ (X : upper_half_plane_relation g ℂ) (Ω : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (N : WittCoordinateLift g),
            a * X * a⁻¹ * (a * Ω * N) = a * X * (a⁻¹ * a) * Ω * N from
            fun X Ω N => by simp only [Matrix.mul_assoc], idempotent_1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = I • (a * fromRows τ (1 : WittCoordinateLift g) * (exists_common_polynomial_denominator a τ)⁻¹) := by
        rw [hcx, Matrix.mul_smul, Matrix.smul_mul]

private theorem inverse_denominator_preserves_cone {a : upper_half_plane_relation g ℂ} (ha : upper_half_plane_relation_condition a) :
    ContinuousOn (fun τ => auxiliary_variable_polynomial_transform a τ * (exists_common_polynomial_denominator a τ)⁻¹) (exi_130 g) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  · refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_)
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (common_denominator_det_ne_zero ha hτ)

theorem nondegenerate_matrix_conditions_hold : nondegenerate_matrix_conditions := by
  intro g
  have h_loc_12219 : ∀ (α : upper_half_plane_relation g ℚ) (τ : WittCoordinateLift g),
      upper_half_plane_action α τ = auxiliary_variable_polynomial_transform (α.map (Rat.cast : ℚ → ℂ)) τ * (exists_common_polynomial_denominator (α.map (Rat.cast : ℚ → ℂ)) τ)⁻¹ :=
    fun _ _ => rfl
  refine ⟨fun γ τ => ?_, fun γ => ?_, fun τ => ?_, fun α hα => ?_⟩
  · have e : (exists_derivation_over_algebraic_extension γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [exists_derivation_over_algebraic_extension]
    rw [h_loc_12219, e]
    rfl
  · refine ⟨map_mem_symplectic_group_1 (Int.castRingHom ℚ) γ.2, fun τ hτ => ?_⟩
    have eva_108 : (den γ.1 τ).det ≠ 0 := common_denominator_det_ne_zero (group_ring_condition_of_germ_bound γ) hτ
    refine ⟨eva_108, fun δ => ?_⟩
    have e : ((δ * γ).1).map (Int.cast : ℤ → ℂ) =
        δ.1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    exact (e ▸ (fractional_action_mul_denominator (δ.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) τ
      (isUnit_iff_ne_zero.mpr eva_108)).2 :)
  · have e₁ : (1 : upper_half_plane_relation g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_one]
      simp
    have e₂ : (-1 : upper_half_plane_relation g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks (-1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [one_apply, apply_ite]
    have hneg : (-1 : WittCoordinateLift g)⁻¹ = -1 := inv_eq_left_inv (by simp)
    refine ⟨?_, ?_⟩
    · rw [h_loc_12219, e₁]
      simp only [auxiliary_variable_polynomial_transform, exists_common_polynomial_denominator, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, inv_one,
        Matrix.mul_one]
    · simp [h_loc_12219, e₂, auxiliary_variable_polynomial_transform, exists_common_polynomial_denominator, hneg]
  · have ha := complex_symplectic_of_rational hα
    refine ⟨inverse_denominator_preserves_cone ha, fun τ hτ => ⟨fractional_action_mem_domain ha hτ, period_operator_conjugation coefficient_norm_estimate hα hτ,
      fun β _ => ?_⟩⟩
    have e : (β * α).map (Rat.cast : ℚ → ℂ) = β.map (Rat.cast : ℚ → ℂ) * α.map (Rat.cast : ℚ → ℂ) :=
      Matrix.map_mul (f := Rat.castHom ℂ)
    rw [h_loc_12219, h_loc_12219 β, h_loc_12219 α, e]
    exact fractional_transform_comp _ _ τ (isUnit_iff_ne_zero.mpr (common_denominator_det_ne_zero ha hτ))

end SiegelGeometry
