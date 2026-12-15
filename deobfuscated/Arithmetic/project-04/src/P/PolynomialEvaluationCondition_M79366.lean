module
public import P.WeightedPolynomialHom_M51505

@[expose] public section

noncomputable section

namespace w_arith.Variants_1.is_surjective_mod_prime.weierstrass_reduction_of_elimination

open Corollaries_1 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def modular_automorphy_factor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma denom_eq_matrix_factor (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = modular_automorphy_factor γ τ := by
  simp [modular_automorphy_factor, ModularGroup.denom_apply]

lemma automorphy_factor_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : modular_automorphy_factor γ τ ≠ 0 := by
  rw [← denom_eq_matrix_factor]
  exact denom_ne_zero _ τ

lemma automorphy_factor_mul_1 (α β : SL(2, ℤ)) (τ : ℍ) :
    modular_automorphy_factor (α * β) τ = modular_automorphy_factor α (β • τ) * modular_automorphy_factor β τ := by
  have hβ := automorphy_factor_ne_zero β τ
  have hz : ((β • τ : ℍ) : ℂ) * modular_automorphy_factor β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [modular_automorphy_factor] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [modular_automorphy_factor, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma jacobi_slash_apply (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    jacobi_slash_action γ F x = F (γ • x.1, x.2 / modular_automorphy_factor γ x.1) := rfl

lemma jacobi_slash_one (F : ℍ × ℂ → ℂ) : jacobi_slash_action 1 F = F := by
  funext x
  simp [jacobi_slash_apply, modular_automorphy_factor]

lemma jacobi_slash_mul (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    jacobi_slash_action (α * β) F = jacobi_slash_action β (jacobi_slash_action α F) := by
  funext x
  simp only [jacobi_slash_apply, mul_smul, automorphy_factor_mul_1, div_div, mul_comm]

end w_arith.Variants_1.is_surjective_mod_prime.weierstrass_reduction_of_elimination

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 UpperHalfPlane Matrix CongruenceSubgroup weierstrass_reduction_of_elimination
open scoped MatrixGroups ModularForm

theorem polynomial_evaluation_condition_44 : weierstrass_reduction_of_elimination := by
  intro h_loc_18302 h_loc_8750 hInv h_arg_9350 N ι _ k g σ u hN hk hlo_136 hσ c₄ c₆ τ τ' μ μ' orbit_height h_loc_19431
  have hstab : ∀ F ∈ weighted_modular_subalgebra k (fun i => g i), ∀ γ : SL(2, ℤ),
      jacobi_slash_action γ F ∈ weighted_modular_subalgebra k (fun i => g i) ∧ (γ ∈ Gamma N → jacobi_slash_action γ F = F) :=
    h_loc_8750 N ι k g hN hlo_136
  let B := weighted_modular_subalgebra k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨jacobi_slash_action γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change jacobi_slash_action 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, jacobi_slash_one])
      mul_smul := fun α β b => Subtype.ext (by
        change jacobi_slash_action (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = jacobi_slash_action α⁻¹ (jacobi_slash_action β⁻¹ b)
        rw [_root_.mul_inv_rev, jacobi_slash_mul])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have aeval_smul_of_homogeneous_2 : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = jacobi_slash_action γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, h_loc_14509, h_loc_5324⟩ := h_arg_9350 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have standard_coordinate_data : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have h_loc_19329 : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), jacobi_slash_action γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [aeval_smul_of_homogeneous_2] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {graded_generator k (fun i => g i) (.inr 0), graded_generator k (fun i => g i) (.inr 1)}
    have h_loc_2541 : B.val '' s = {weighted_polynomial_hom 4 ModularForm.E₄, weighted_polynomial_hom 6 ModularForm.E₆} := by
      simp [s, graded_generator, augmented_weighted_family]
    rw [← h_loc_2541, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have h_le_7033 : c = b := Subtype.val_injective hcb
    subst h_le_7033
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [h_loc_14509, hψ, ← orbit_height.2.1, h_loc_19431.2.1]
        simp [graded_generator, augmented_weighted_family, weighted_polynomial_hom]
      · change φ _ = ψ _
        rw [h_loc_5324, hψ, ← orbit_height.2.2, h_loc_19431.2.2]
        simp [graded_generator, augmented_weighted_family, weighted_polynomial_hom]
    exact hle hc
  obtain ⟨γ, hγ⟩ := h_loc_18302 SL(2, ℤ) (Gamma N) B φ ψ inferInstance standard_coordinate_data h_loc_19329
  refine ⟨γ, fun i => ?_⟩
  have com_102 := hγ (γ⁻¹ • graded_generator k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, aeval_smul_of_homogeneous_2, inv_inv, jacobi_slash_apply] at com_102
  rw [com_102]
  simp only [graded_generator, augmented_weighted_family, Sum.elim_inl, weighted_polynomial_hom, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      modular_automorphy_factor γ τ' from denom_eq_matrix_factor γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end w_arith.Variants_1.is_surjective_mod_prime
