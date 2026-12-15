module
public import P.PrimePowerFiberScaling_M78551
public import P.WeierstrassHomothety_M89171
public import P.TorsionCoordinateFourierExpansion_M29212

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def automorphy_factor (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma automorphy_factor_mul_smul_and_ne_zero (g : SL(2, ℤ)) (τ : ℍ) :
    automorphy_factor g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ automorphy_factor g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : automorphy_factor g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [automorphy_factor] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, automorphy_factor]
  exact mul_div_cancel₀ _ hf

private lemma cast_special_linear_determinant {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma mem_smul_lattice_iff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (period_pair_of_tau (g • τ)).lattice ↔ automorphy_factor g τ * x ∈ (period_pair_of_tau τ).lattice := by
  obtain ⟨key, hf⟩ := automorphy_factor_mul_smul_and_ne_zero g τ
  have dif_105 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := cast_special_linear_determinant g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = automorphy_factor g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [automorphy_factor] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = automorphy_factor g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [automorphy_factor] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * dif_105

private lemma scaled_period_transform_mod_lattice (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (period_pair_of_tau τ).lattice, automorphy_factor g τ *
      scaled_period_vector p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = scaled_period_vector p v τ + ℓ := by
  have : NeZero p := ⟨(prime_power_fiber_scaling_of_one_lt p).ne_zero⟩
  obtain ⟨key, -⟩ := automorphy_factor_mul_smul_and_ne_zero g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have dif_105 : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := cast_special_linear_determinant g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * dif_105
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * dif_105
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (prime_power_fiber_scaling_of_one_lt p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [scaled_period_vector, automorphy_factor, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem modular_torsion_value_smul (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    modular_torsion_value p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      automorphy_factor g τ ^ 2 * modular_torsion_value p v τ := by
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_and_ne_zero g τ
  obtain ⟨eval_weighted_homogeneous_smul_1, -, -⟩ := weierstrass_homothety (period_pair_of_tau τ) (period_pair_of_tau (g • τ)) _ hf
    (mem_smul_lattice_iff g τ)
  obtain ⟨ℓ, hℓ, h⟩ := scaled_period_transform_mod_lattice p g v τ
  rw [modular_torsion_value, modular_torsion_value, eval_weighted_homogeneous_smul_1, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem upper_half_plane_transformation (g : SL(2, ℤ)) (τ : ℍ) :
    upper_half_plane_function (g • τ) = automorphy_factor g τ ^ 4 * upper_half_plane_function τ ∧
      upper_half_plane_function_1 (g • τ) = automorphy_factor g τ ^ 6 * upper_half_plane_function_1 τ ∧
      upper_half_plane_value (g • τ) = automorphy_factor g τ ^ 12 * upper_half_plane_value τ := by
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_and_ne_zero g τ
  obtain ⟨-, h₂, h₃⟩ := weierstrass_homothety (period_pair_of_tau τ) (period_pair_of_tau (g • τ)) _ hf
    (mem_smul_lattice_iff g τ)
  have h₄ : upper_half_plane_function (g • τ) = automorphy_factor g τ ^ 4 * upper_half_plane_function τ := by
    rw [upper_half_plane_function, upper_half_plane_function, h₂]; ring
  have h₆ : upper_half_plane_function_1 (g • τ) = automorphy_factor g τ ^ 6 * upper_half_plane_function_1 τ := by
    rw [upper_half_plane_function_1, upper_half_plane_function_1, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [upper_half_plane_value, upper_half_plane_value, h₄, h₆]
  ring

theorem multivariate_valuation_condition_holds : modular_torsion_transformation_law := by
  intro p _ g v τ
  exact modular_torsion_value_smul p g v τ

theorem modular_valuation_condition_holds_1 : modular_torsion_coordinate_invariance := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_and_ne_zero g τ
  obtain ⟨h₄, h₆, hΔ⟩ := upper_half_plane_transformation g τ
  have h_ne_zero_204 : automorphy_factor g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [modular_torsion_coordinate]
  · rw [modular_torsion_value_smul, h₄, h₆, hΔ]
    generalize automorphy_factor g τ = f at h_ne_zero_204 ⊢
    rw [show f ^ 4 * upper_half_plane_function τ * (f ^ 6 * upper_half_plane_function_1 τ) * (f ^ 2 * modular_torsion_value p v τ) =
        f ^ 12 * (upper_half_plane_function τ * upper_half_plane_function_1 τ * modular_torsion_value p v τ) by ring, mul_div_mul_left _ _ h_ne_zero_204]
  · rw [modular_torsion_value_smul, h₄, hΔ]
    generalize automorphy_factor g τ = f at h_ne_zero_204 ⊢
    rw [show (f ^ 4 * upper_half_plane_function τ) ^ 2 * (f ^ 2 * modular_torsion_value p v τ) ^ 2 =
        f ^ 12 * (upper_half_plane_function τ ^ 2 * modular_torsion_value p v τ ^ 2) by ring, mul_div_mul_left _ _ h_ne_zero_204]
  · rw [modular_torsion_value_smul, h₆, hΔ]
    generalize automorphy_factor g τ = f at h_ne_zero_204 ⊢
    rw [show f ^ 6 * upper_half_plane_function_1 τ * (f ^ 2 * modular_torsion_value p v τ) ^ 3 =
        f ^ 12 * (upper_half_plane_function_1 τ * modular_torsion_value p v τ ^ 3) by ring, mul_div_mul_left _ _ h_ne_zero_204]

end Corollaries_1.IterateUpperBound
