module
public import P.DerivationRankConditions_M93282
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def siegel_transform_2 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def symplectic_block_factor (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (siegel_transform_2 γ τ)⁻¹

private def symplectic_matrix_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma symplectic_factor_eq_mul_inv (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_block_factor γ τ = symplectic_matrix_action γ τ * (siegel_transform_2 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma symplectic_block_difference_1 {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma transpose_mul_lower_left_symm {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma conj_transpose_int_cast (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma sub_conj_transpose_of_symmetric_1 {Z : Matrix (Fin g) (Fin g) ℂ} (int_109 : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, int_109.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma re_dot_im_matrix_eq_sum (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma re_dot_im_matrix_pos {Z : Matrix (Fin g) (Fin g) ℂ} (int_109 : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [re_dot_im_matrix_eq_sum]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (int_109.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := int_109.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := int_109.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma siegel_adjoint_difference {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (siegel_transform_2 γ τ)ᴴ * symplectic_matrix_action γ τ - (symplectic_matrix_action γ τ)ᴴ * siegel_transform_2 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := transpose_mul_lower_left_symm hγ
  simp only [siegel_transform_2, symplectic_matrix_action, conjTranspose_add, conjTranspose_mul, conj_transpose_int_cast]
  exact symplectic_block_difference_1 h₁ h₂ h₃

private lemma transpose_siegel_mul_eq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (siegel_transform_2 γ τ)ᵀ * symplectic_matrix_action γ τ = (symplectic_matrix_action γ τ)ᵀ * siegel_transform_2 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := transpose_mul_lower_left_symm hγ
  have := symplectic_block_difference_1 (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [siegel_transform_2, symplectic_matrix_action, transpose_add, transpose_mul, hτ.eq] using this

theorem siegel_transform_det_ne_zero {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    (siegel_transform_2 γ τ).det ≠ 0 := by
  intro dif_105
  obtain ⟨v, wed_100, h_loc_24619⟩ := exists_mulVec_eq_zero_iff.2 dif_105
  have key := siegel_adjoint_difference hγ τ
  rw [sub_conj_transpose_of_symmetric_1 hτ.1] at key
  have h0 : star v ⬝ᵥ (((siegel_transform_2 γ τ)ᴴ * symplectic_matrix_action γ τ - (symplectic_matrix_action γ τ)ᴴ * siegel_transform_2 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_loc_24619, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_loc_24619, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := re_dot_im_matrix_pos hτ.2 wed_100
    rw [h0] at this
    simp at this

private lemma symplectic_block_factor_symmetric {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    (symplectic_block_factor γ τ).IsSymm := by
  have hM : IsUnit (siegel_transform_2 γ τ).det := isUnit_iff_ne_zero.2 (siegel_transform_det_ne_zero hγ hτ)
  have h_loc_6215 : IsUnit (siegel_transform_2 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := transpose_siegel_mul_eq hγ hτ.1
  rw [IsSymm, symplectic_factor_eq_mul_inv, transpose_mul, transpose_nonsing_inv]
  calc ((siegel_transform_2 γ τ)ᵀ)⁻¹ * (symplectic_matrix_action γ τ)ᵀ
      = ((siegel_transform_2 γ τ)ᵀ)⁻¹ * ((symplectic_matrix_action γ τ)ᵀ * siegel_transform_2 γ τ) * (siegel_transform_2 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((siegel_transform_2 γ τ)ᵀ)⁻¹ * ((siegel_transform_2 γ τ)ᵀ * symplectic_matrix_action γ τ) * (siegel_transform_2 γ τ)⁻¹ := by
        rw [h]
    _ = symplectic_matrix_action γ τ * (siegel_transform_2 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ h_loc_6215, Matrix.one_mul]

private lemma im_symplectic_factor {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    imC (symplectic_block_factor γ τ) = ((siegel_transform_2 γ τ)⁻¹)ᴴ * imC τ * (siegel_transform_2 γ τ)⁻¹ := by
  have hM : IsUnit (siegel_transform_2 γ τ).det := isUnit_iff_ne_zero.2 (siegel_transform_det_ne_zero hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((siegel_transform_2 γ τ)⁻¹)ᴴ * ((siegel_transform_2 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := siegel_adjoint_difference hγ τ
  rw [sub_conj_transpose_of_symmetric_1 hτ.1] at key
  have e : (2 * I) • imC (symplectic_block_factor γ τ) =
      (2 * I) • (((siegel_transform_2 γ τ)⁻¹)ᴴ * imC τ * (siegel_transform_2 γ τ)⁻¹) := by
    calc (2 * I) • imC (symplectic_block_factor γ τ) = symplectic_block_factor γ τ - (symplectic_block_factor γ τ)ᴴ :=
          (sub_conj_transpose_of_symmetric_1 (symplectic_block_factor_symmetric hγ hτ)).symm
      _ = ((siegel_transform_2 γ τ)⁻¹)ᴴ * ((siegel_transform_2 γ τ)ᴴ * symplectic_matrix_action γ τ -
            (symplectic_matrix_action γ τ)ᴴ * siegel_transform_2 γ τ) * (siegel_transform_2 γ τ)⁻¹ := by
          simp only [symplectic_factor_eq_mul_inv, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((siegel_transform_2 γ τ)⁻¹)ᴴ * imC τ * (siegel_transform_2 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem siegel_symplectic_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) : Siegel_1 (symplectic_block_factor γ τ) := by
  refine ⟨symplectic_block_factor_symmetric hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (symplectic_block_factor_symmetric hγ hτ).map _
  · have hM : IsUnit (siegel_transform_2 γ τ).det :=
      isUnit_iff_ne_zero.2 (siegel_transform_det_ne_zero hγ hτ)
    have hw : (siegel_transform_2 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (siegel_transform_2 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := re_dot_im_matrix_pos hτ.2 hw
    have e := re_dot_im_matrix_eq_sum (symplectic_block_factor γ τ) (fun i => (x i : ℂ))
    rw [im_symplectic_factor hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem siegel_transform_im_det {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    ((symplectic_block_factor γ τ).map Complex.im).det * ‖(siegel_transform_2 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (siegel_transform_2 γ τ).det := isUnit_iff_ne_zero.2 (siegel_transform_det_ne_zero hγ hτ)
  have dif_105 : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (siegel_transform_2 γ τ)⁻¹.det * (siegel_transform_2 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (siegel_transform_2 γ τ)⁻¹.det * starRingEnd ℂ (siegel_transform_2 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [dif_105, dif_105, im_symplectic_factor hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (siegel_transform_2 γ τ)⁻¹.det *
    starRingEnd ℂ (siegel_transform_2 γ τ).det) * hinv + (imC τ).det * hs

end w_arith.AbelianHeights_1
