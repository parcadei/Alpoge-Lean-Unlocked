module

public import P.DetMapIntCastReal_M35532

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

theorem modular_expansion_condition_1.modular_kernel_invariant_right (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modular_kernel c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = modular_kernel c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, h_loc_11455, exh_100⟩ := H.exists_equivariant_modular_family
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, h_loc_480⟩ := exh_100 ψ hψ τ₂
  obtain ⟨Y₂, h_loc_1239⟩ := exh_100 _ dif_105 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_loc_1239 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (h_loc_480 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [h_loc_11455 ψ hψ g]

end PrimeValuations.E
