module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace PrimeResidueField_3

variable {p : ℕ} [Fact p.Prime]

theorem prod_residue_character_sq (x : Fin 3 → ZMod p) :
    ∏ i, residue_character_1 (1 * 1 * x i ^ 2) = residue_character_1 (x ⬝ᵥ x) := by
  unfold residue_character_1
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem weil_action_translation (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : representation_condition ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    tensor_action_1 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      residue_character_1 (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have hlo_156 : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have h_loc_19828 : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have hei_103 : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, h_le_5044⟩ := hρ.2.2.2 g hlo_156
  have hc1 : c = 1 := hc h_loc_19828
  have hentry : ∀ a b, ρ g a b = if b = a then residue_character_1 (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [h_le_5044, hc1, h_loc_19828, hei_103, one_mul, one_mul]
  unfold tensor_action_1
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [prod_residue_character_sq]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end PrimeResidueField_3

theorem prime_residue_character_condition : prime_residue_condition_82 := by
  intro hT hS h_loc_18205 h_arg_1534 h_arg_3947 p n s k _ κ ρ hp hType h_loc_24298 hρ
  refine ⟨?_, h_loc_18205 p n s k κ hp hType h_loc_24298⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType h_loc_24298 hρ
  have h_loc_19450 := h_arg_3947 p k ρ (fun x τ => torsion_coordinate_value κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact h_loc_19450 γ x τ
  · obtain ⟨x, τ, hx⟩ := h_arg_1534 p n κ hp hType.1 h_loc_24298
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType h_loc_24298 τ x, PrimeResidueField_3.weil_action_translation ρ hρ]
  · intro x τ
    exact hC τ x

end w_arith.Variants_1.is_surjective_mod_prime
