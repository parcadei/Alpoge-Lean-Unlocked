module
public import P.PolynomialRelationCondition_M49949

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

private theorem siegel_transform_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegel_transform (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_loc_5274 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have h_loc_5346 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [siegel_transform, siegel_matrix_transform, period_matrix_action, h_loc_5274, h12, h21, h_loc_5346]

private theorem symplectic_inv_mul {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem polynomial_support_condition_holds_5 : polynomial_support_condition_9 := by
  intro hact h_loc_10644 h_loc_2086 trace_bound_of_entry_bounds g
  obtain ⟨c, hc, hτ⟩ := h_loc_10644 g
  obtain ⟨M₁, hM₁⟩ := h_loc_2086 g c hc
  refine ⟨2 * max M₁ 1, by positivity, ?_⟩
  intro M hM hdvd τ h_mem_2368
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left M₁ 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ h_mem_2368
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ h_mem_2368
  obtain ⟨f, hf⟩ := hM₁ M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have h_loc_5323 := trace_bound_of_entry_bounds g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplectic_inv_mul, siegel_transform_one] at h_loc_5323

end w_arith.AbelianHeights_1
