module

public import P.FourierCoefficientsVanish_M93434
public import P.ExtOfProjections_M90692

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private theorem residue_character_sum_adjugate (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : residue_character_sum c ψ.uniform_basis_bound_adjugate a b d = residue_character_sum c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (prime_residue_element d (-b) a)
  have hX : (prime_residue_element d (-b) a : residue_ring_mod_nat p).adjugate = prime_residue_element a b d := by
    simp [prime_residue_element, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [residue_character_sum]
  rw [h, mul_comm a d]

private theorem character_sum_adjugate (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    residue_character_sum c ψ.uniform_basis_bound_adjugate a b (-d) = residue_character_sum c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-prime_residue_element d b (-a))
  have hX : (-prime_residue_element d b (-a) : residue_ring_mod_nat p).adjugate = prime_residue_element a b (-d) := by
    simp [prime_residue_element, Matrix.adjugate_fin_two_of]
  rw [hX, H.of_power_series_coeff_neg hF hψ] at h
  simp only [residue_character_sum]
  rw [h]
  congr 1
  ring

private theorem pow_character_sub_swap {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem component_zero_adjugate (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    residue_component_value 0 c ψ.uniform_basis_bound_adjugate m₀ = residue_component_value 1 c ψ m₀ := by
  simp only [residue_component_value, residue_character_sum_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem component_one_adjugate (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    residue_component_value 1 c ψ.uniform_basis_bound_adjugate m₀ = residue_component_value 0 c ψ m₀ := by
  simp only [residue_component_value, residue_character_sum_adjugate H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem aux_kernel_adjugate_swap (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (τ₁ τ₂ : ℍ) : residue_kernel_1 c ψ.uniform_basis_bound_adjugate m₀ τ₂ τ₁ = residue_kernel_1 c ψ m₀ τ₁ τ₂ := by
  simp only [residue_kernel_1, residue_character_sum_adjugate H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact pow_character_sub_swap ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def residue_triple_equiv (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem modular_pair_adjugate_swap (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) (τ₁ τ₂ : ℍ) : modular_pair_value c ψ.uniform_basis_bound_adjugate τ₂ τ₁ = modular_pair_value c ψ τ₁ τ₂ := by
  unfold modular_pair_value
  conv_rhs => rw [← (residue_triple_equiv p).tsum_eq]
  congr 1
  funext x
  rw [character_sum_adjugate hF H hψ]
  simp only [residue_triple_equiv, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem residue_kernel_adjugate_swap (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) (τ₁ τ₂ : ℍ) : residue_kernel c ψ.uniform_basis_bound_adjugate m₀ τ₂ τ₁ = residue_kernel c ψ m₀ τ₁ τ₂ := by
  simp only [residue_kernel]
  rw [component_zero_adjugate H hψ, component_one_adjugate H hψ,
    aux_kernel_adjugate_swap H hψ, modular_pair_adjugate_swap hF H hψ,
    mul_comm (qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀))]

private theorem residue_value_adjugate (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    residue_integer_value c ψ.uniform_basis_bound_adjugate m₀ = residue_integer_value c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [residue_integer_value]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem modular_expansion_condition_1.modular_kernel_swap (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (τ₁ τ₂ : ℍ) : two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ = two_variable_modular_kernel c ψ.uniform_basis_bound_adjugate m₀ N₀ τ₂ τ₁ := by
  have he : Even (residue_integer_value c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [residue_integer_value]; ring⟩
  simp only [two_variable_modular_kernel, paired_modular_sum, H.modular_relation_none_eq hψ, adjugate_swaps_extensions]
  rw [residue_kernel_adjugate_swap hF H hψ,
    residue_value_adjugate H hψ, ← neg_sub (modular_discriminant τ₁) (modular_discriminant τ₂), he.neg_zpow]
  ring

end PrimeValuations.E
