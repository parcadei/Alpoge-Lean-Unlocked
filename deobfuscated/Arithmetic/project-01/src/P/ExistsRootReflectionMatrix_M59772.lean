module
public import P.ExistsRootReflectionMatrix_M45764
public import P.ExistsPeriodTranslation_M72983
public import P.CastMatrixMulEqOne_M23358
public import P.PeriodTransformSymmetric_M94829
public import P.SymplecticBlockFactorCocycle_M07032
public import P.DotProductCongruenceTransform_M38630
public import P.PeriodTransformMatrixMemSymplecticGrou_M61820

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

structure IntegralSymplecticAction (g M : ℕ) extends SmoothDomainSurjection g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  matrix_mem_symplectic_group : matrix ∈ symplecticGroup (Fin g) ℤ
  arithmetic_action_block_formula : ∀ τ, Siegel_1 τ → act τ = symplectic_block_factor matrix τ

def IntegralSymplecticAction.exists_root_reflection_matrix (g M : ℕ) : IntegralSymplecticAction g M :=
  { SmoothDomainSurjection.exists_root_reflection_matrix g M with
    matrix := 1
    matrix_mem_symplectic_group := one_mem _
    arithmetic_action_block_formula := fun τ _ => by
      show τ = _
      rw [symplectic_block_factor, siegel_transform_2,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def IntegralSymplecticAction.comp {M : ℕ} (Γ₂ Γ₁ : IntegralSymplecticAction g M) : IntegralSymplecticAction g M :=
  { Γ₂.toSmoothDomainSurjection.comp Γ₁.toSmoothDomainSurjection with
    matrix := Γ₂.matrix * Γ₁.matrix
    matrix_mem_symplectic_group := mul_mem Γ₂.matrix_mem_symplectic_group Γ₁.matrix_mem_symplectic_group
    arithmetic_action_block_formula := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.arithmetic_action_block_formula τ hτ, Γ₂.arithmetic_action_block_formula _ (siegel_symplectic_action Γ₁.matrix_mem_symplectic_group hτ), symplectic_block_factor_cocycle Γ₁.matrix_mem_symplectic_group _ hτ] }

theorem IntegralSymplecticAction.homogeneous_binary_comp_apply {M : ℕ} (Γ₂ Γ₁ : IntegralSymplecticAction g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem IntegralSymplecticAction.siegel_act {M : ℕ} (Γ : IntegralSymplecticAction g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : Siegel_1 (Γ.act τ) := by
  rw [Γ.arithmetic_action_block_formula τ hτ]
  exact siegel_symplectic_action Γ.matrix_mem_symplectic_group hτ

theorem Siegel_1.siegel_first_entry_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel_1 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem exists_symplectic_translation {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : IntegralSymplecticAction (g + 1) M, ∀ τ, Siegel_1 τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := exists_period_translation (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := integral_block_matrix_1 g k
    matrix_mem_symplectic_group := integral_block_symplectic k
    arithmetic_action_block_formula := fun τ _ => by rw [hΘ, integral_block_action] }, fun τ _ => hΘ τ⟩

theorem exists_symplectic_integral_congruence {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : IntegralSymplecticAction g M, ∀ τ, Siegel_1 τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := exists_congruence_action_eq_conjugation hM h4 hU
  exact ⟨{ Θ with
    matrix := integral_block_matrix_or_identity U
    matrix_mem_symplectic_group := unimodular_block_symplectic hU
    arithmetic_action_block_formula := fun τ _ => by rw [hΘ, unimodular_block_action hU] }, fun τ _ => hΘ τ⟩

theorem exists_symplectic_inversion {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : IntegralSymplecticAction (g + 1) M, ∀ τ, Siegel_1 τ → Γ.act τ = period_matrix_first_pivot_transform τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := exists_period_matrix_transform (g := g) hM h4
  refine ⟨{ Θ with
    matrix := integral_period_matrix g
    matrix_mem_symplectic_group := period_transform_matrix_mem_symplectic_group
    arithmetic_action_block_formula := fun τ hτ => by rw [hΘ, symplectic_factor_eq_period_transform hτ.siegel_first_entry_ne_zero] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := siegel_transform_im_det period_transform_matrix_mem_symplectic_group hτ
  rw [det_siegel_transform_eq_first_entry, symplectic_factor_eq_period_transform hτ.siegel_first_entry_ne_zero] at h
  rw [show Θ.act τ = period_matrix_first_pivot_transform τ from hΘ τ]
  exact h

theorem IntegralSymplecticAction.bdd_above_siegel_im_det {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    BddAbove (Set.range fun Γ : IntegralSymplecticAction g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := exists_uniform_siegel_det_lower_bound hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.matrix_mem_symplectic_group
  have hpos : 0 < ‖(siegel_transform_2 Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := siegel_transform_im_det Γ.matrix_mem_symplectic_group hτ
  rw [← Γ.arithmetic_action_block_formula τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end w_arith.AbelianHeights_1
