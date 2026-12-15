module
public import P.DetMapIntCastReal_M58111

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

theorem modular_expansion_condition_1.modular_kernel_invariant_right (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modular_kernel c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = modular_kernel c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, h_loc_11455, exh_100⟩ := H.exists_equivariant_modular_family
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ]
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one, one_mul]
  obtain ⟨Y₁, h_loc_480⟩ := exh_100 ψ hψ τ₂
  obtain ⟨Y₂, h_loc_1239⟩ := exh_100 _ dif_105 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_loc_1239 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (h_loc_480 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [h_loc_11455 ψ hψ g]

end Corollaries_1
