module

public import P.AlgebraicRelationOfCofiniteSpecializat_M84902

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem fourier_coefficients_vanish {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

theorem modular_expansion_condition_1.of_power_series_coeff_neg (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t)
    (m : ℤ) (X : residue_ring_mod_nat p) : c ψ m (-X) = c ψ m X := by
  obtain ⟨-, -, H⟩ := H
  obtain ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, hinv, -, hei_109, -⟩ := H ψ hψ
  have analytic_condition_12 : ∀ τ : ℍ, ModularGroup.S • ModularGroup.S • τ = τ := by
    intro τ
    have hS : ModularGroup.S * ModularGroup.S = -1 :=
      Subtype.ext (by simpa using ModularGroup.S_mul_S_eq)
    rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]
  have hsym : ∀ τ, F ψ (-X) τ = F ψ X τ := by
    intro τ
    have h1 := hinv X (ModularGroup.S • τ)
    rw [analytic_condition_12] at h1
    simp_rw [hinv _ τ] at h1
    rw [h1, ← (hF p).1 (fun Z => F ψ Z τ) X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  rcases lt_or_ge m (-(m₀ : ℤ)) with hm | hm
  · rw [hei_109 m _ hm, hei_109 m _ hm]
  have hd : ∀ τ : ℍ, HasSum (fun n : ℕ => ((c ψ ((n : ℤ) - m₀) (-X) : ℂ) -
      c ψ ((n : ℤ) - m₀) X) * qParam p τ ^ n) 0 := by
    intro τ
    have h1 := ((parabolic_lie_automorphism_exp_of_nilpotent_ad (-X)).2 τ).sub ((parabolic_lie_automorphism_exp_of_nilpotent_ad X).2 τ)
    rw [hsym τ, sub_self] at h1
    simpa only [sub_mul] using h1
  have h0 := fourier_coefficients_vanish (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) hd
    (m + m₀).toNat
  rw [sub_eq_zero, Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h0
  exact_mod_cast h0

end PrimeValuations.E
