module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace slash_action_equivariance

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem tensor_action_one (φ : (Fin 3 → ZMod p) → ℂ) : tensor_action_1 ρ 1 φ = φ := by
  funext x
  simp only [tensor_action_1, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem tensor_action_smul_apply (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : tensor_action_1 ρ g (fun y => c * φ y) x = c * tensor_action_1 ρ g φ x := by
  simp only [tensor_action_1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem tensor_action_zero (g : SL(2, ZMod p)) : tensor_action_1 ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [tensor_action_1]

theorem slash_tensor_action (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * tensor_action_1 ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * tensor_action_1 ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, tensor_action_1, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def modular_family_transform_law (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem modular_family_transform_law.mul (hm : tensor_action_mul_3) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : modular_family_transform_law ρ k F c γ) (hδ : modular_family_transform_law ρ k F d δ) : modular_family_transform_law ρ k F (c * d) (γ * δ) := by
  intro x τ
  have h_loc_24996 : F x ∣[k] γ = fun τ =>
      c * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, h_loc_24996, slash_tensor_action]
  simp only [hδ _ τ, tensor_action_smul_apply, map_mul, hm p ρ]
  ring

theorem modular_family_transform_law.exi_104 (hm : tensor_action_mul_3) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : modular_family_transform_law ρ k F 1 γ) : modular_family_transform_law ρ k F 1 γ⁻¹ := by
  intro x τ
  have hlo_120 : ∀ y, F y τ = tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have h_loc_24996 : F y ∣[k] γ = fun τ =>
        1 * tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, h_loc_24996, slash_tensor_action, one_mul]
  rw [one_mul, show (fun y => F y τ) = tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext hlo_120, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    tensor_action_one]

theorem modular_st_cube_eq_s_square : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem modular_s_fourth_power : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem modular_multiplier_eq_one (hm : tensor_action_mul_3) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (eva_108 : ∃ x τ, F x τ ≠ 0) (hT : modular_family_transform_law ρ k F 1 ModularGroup.T) (hS : modular_family_transform_law ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := eva_108
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [modular_st_cube_eq_s_square] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, tensor_action_1 ρ g (tensor_action_1 ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, modular_s_fourth_power, map_one, tensor_action_one]
  obtain ⟨x, hx⟩ : ∃ x, tensor_action_1 ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, tensor_action_zero] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have exists_mvpolynomial_of_bivariate : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 exists_mvpolynomial_of_bivariate with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have house_zero_2 : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have hlo_120 : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [house_zero_2, SlashAction.zero_slash] at hlo_120
    exact absurd (congrFun hlo_120 τ₀) h₀
  · exact sub_eq_zero.1 h

end slash_action_equivariance

open slash_action_equivariance in
theorem slash_equivariance_of_residue_condition (h : tensor_action_mul_3) : slash_action_equivariance := by
  intro p _ k ρ F C eva_108 hT hS γ x τ
  have h_le_7708 : modular_family_transform_law ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have lift_of_bounded_product : modular_family_transform_law ρ k F C ModularGroup.S := hS
  obtain rfl := modular_multiplier_eq_one ρ h eva_108 h_le_7708 lift_of_bounded_product
  have szp_100 : ∀ γ : SL(2, ℤ), modular_family_transform_law ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact lift_of_bounded_product
      · exact h_le_7708
    | one =>
      intro x τ
      simp [tensor_action_one]
    | mul g g' _ _ hg hg' =>
      have height_bound_prod := hg.mul ρ h hg'
      rwa [one_mul] at height_bound_prod
    | inv g _ hg => exact hg.exi_104 ρ h
  rw [szp_100 γ x τ, one_mul]

end w_arith.Variants_1.is_surjective_mod_prime
