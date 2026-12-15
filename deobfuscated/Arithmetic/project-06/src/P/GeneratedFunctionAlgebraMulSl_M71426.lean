module
public import P.ModularKernelInvariantRight_M40869
public import P.LiftDifferentialSumEq_M01697
public import P.DetMapIntCastReal_M66847
public import P.ModularDiscriminantSmul_M92674

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private lemma generated_function_algebra_mul_sl (g : SL(2, ℤ)) (ψ : residue_ring_mod_nat p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma modular_expansion_condition_1.residue_integer_value_invariant (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : residue_integer_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = residue_integer_value c ψ m₀ := by
  unfold residue_integer_value
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma kernel_exponential_factorization (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    residue_kernel c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-residue_component_value 0 c ψ m₀) * modular_kernel c ψ m₀ τ₁ τ₂ *
      Complex.exp (-residue_theta_value 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (residue_theta_value 0 c ψ τ₁)
  rw [residue_kernel, modular_kernel, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma modular_expansion_condition_1.discriminant_q_factorization (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ paired_residue_value c ψ m₀ N₀ *
      (modular_kernel c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * residue_modular_function 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.residue_modular_discriminant_power_identity ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have h_loc_5479 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (residue_theta_value 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_loc_19667 : Complex.exp (24 * residue_theta_value 0 c ψ τ₁) = Complex.exp (residue_theta_value 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ paired_residue_value c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (prime_residue_index ψ + p)) / (qParam p τ₁ ^ residue_component_value 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((prime_residue_index ψ : ℤ) + p) = ((N₀ * (prime_residue_index ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [paired_residue_value, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * residue_component_value 0 c ψ m₀ = residue_component_value 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (prime_residue_index ψ + p)) =
      (residue_modular_function 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (residue_theta_value 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_loc_19667]
    field_simp
  have hA : qParam p τ₁ ^ residue_component_value 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [two_variable_modular_kernel, kernel_exponential_factorization, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ = J
  generalize qParam p τ₁ ^ residue_component_value 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * modular_kernel c ψ m₀ τ₁ τ₂ ^ 24 *
    residue_modular_function 0 ψ τ₁ ^ N₀ * residue_modular_function 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem modular_expansion_condition_1.paired_residue_transform_smul (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      two_variable_modular_kernel c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          paired_residue_value c ψ m₀ N₀) * two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.modular_kernel_invariant_right hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (generated_function_algebra_mul_sl g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.discriminant_q_factorization ht hψ', H.discriminant_q_factorization ht hψ, h0, hY τ₁ hτ₁,
    discriminant_ratio_transform (hψ ▸ ht) g τ₂, modular_discriminant_smul, H.residue_integer_value_invariant hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end Corollaries_1
