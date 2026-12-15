module

public import P.ModularKernelInvariantRight_M52557
public import P.ExtOfProjections_M90692
public import P.DetMapIntCastReal_M66847
public import P.ModularDiscriminantSmul_M92674

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

theorem PairedCoordinateIndices.GeneratedFunctionAlgebra.height_estimate_of_quartic_duplication (hψ : ψ.GeneratedFunctionAlgebra t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma modular_expansion_condition_1.residue_integer_value_invariant (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (g : SL(2, ℤ)) : residue_integer_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = residue_integer_value c ψ m₀ := by
  unfold residue_integer_value
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma kernel_exponential_factorization (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    residue_kernel c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-residue_component_value 0 c ψ m₀) * modular_kernel c ψ m₀ τ₁ τ₂ *
      Complex.exp (-residue_theta_value 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (residue_theta_value 0 c ψ τ₁)
  rw [residue_kernel, modular_kernel, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem modular_expansion_condition_1.discriminant_q_factorization (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (τ₁ τ₂ : ℍ) :
    two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ paired_residue_value c ψ m₀ N₀ *
      (modular_kernel c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none) * paired_modular_sum 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * projective_modular_product (ext 0 ψ N₀) τ₁) / (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.residue_modular_discriminant_power_identity hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (residue_theta_value 0 c ψ τ₁)
  have h_loc_19667 : Complex.exp (24 * residue_theta_value 0 c ψ τ₁) = Complex.exp (residue_theta_value 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ residue_component_value 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [two_variable_modular_kernel, kernel_exponential_factorization, paired_residue_value, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, paired_modular_sum, modular_product_add, ← (div_eq_iff hE).2 hU, h_loc_19667]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ = J
  generalize qParam p τ₁ ^ residue_component_value 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem modular_expansion_condition_1.paired_residue_transform_smul (H : modular_expansion_condition_1 t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.GeneratedFunctionAlgebra t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      two_variable_modular_kernel c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          paired_residue_value c ψ m₀ N₀) * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.modular_kernel_invariant_right hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).GeneratedFunctionAlgebra t := hψ.height_estimate_of_quartic_duplication g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.discriminant_q_factorization hψ', H.discriminant_q_factorization hψ, h0, hY τ₁ hτ₁,
    H.modular_expansion_transform hψ g τ₂, ext_of_projections (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [PrimeValuations.H.det_approx_eq]), modular_discriminant_smul, H.residue_integer_value_invariant hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end PrimeValuations.E
