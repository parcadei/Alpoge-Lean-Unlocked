module
public import P.PrimePowerFiberScaling_M78551
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.TorsionCoordinateFourierExpansion_M29212
public import P.FgAdjoinAndIsTranscendenceBasis_M91905
public import P.PlaneInterpolationBound_M76427
public import P.EisensteinFourIntegralModularExpansion_M37124
public import P.InverseDiscriminantExpansion_M56969
public import P.PowFinrankMulLePlaceProd_M42481
public import P.InvPowMemPrimeComplexSubring_M73662
public import P.MapResiduePowerSeries_M32463

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def modular_series_component (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def residue_pair_series_1 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * residue_pair_series p v

private theorem has_series_congr {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : has_modular_expansion p A f φ) (hfg : ∀ τ, f τ = g τ) : has_modular_expansion p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem modular_expansion_neg {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : has_modular_expansion p A f φ) : has_modular_expansion p A (fun τ => -f τ) (-φ) := by
  refine has_series_congr ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.expansion_const_mul (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem scaled_torsion_value_expansion (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0) :
    has_modular_expansion p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * modular_torsion_value p v τ)
      (residue_pair_series_1 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (modular_torsion_value_expansion p v wed_100).expansion_const_mul (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [residue_pair_series_1, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem modular_expansion_of_eisenstein_data (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (wed_100 : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : has_modular_expansion p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : has_modular_expansion p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : has_modular_expansion p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    has_modular_expansion p p (fun τ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ)
      (modular_series_component k e₄ e₆ d (residue_pair_series_1 p v)) := by
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  have int_109 := scaled_torsion_value_expansion p v wed_100
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine has_series_congr (modular_expansion_neg (((hd.mul hp h₄).mul hp h₆).mul hp int_109)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [valuation_exponent_1, modular_torsion_coordinate, upper_half_plane_function_eq_scaled_eisenstein, eisenstein_six_normalization, upper_half_plane_value_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine has_series_congr ((hd.mul hp (h₄.pow hp 2)).mul hp (int_109.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [valuation_exponent_1, modular_torsion_coordinate, upper_half_plane_function_eq_scaled_eisenstein, upper_half_plane_value_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine has_series_congr (modular_expansion_neg ((hd.mul hp h₆).mul hp (int_109.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [valuation_exponent_1, modular_torsion_coordinate, eisenstein_six_normalization, upper_half_plane_value_eq_discriminant]
    push_cast
    norm_num
    field_simp
    ring

private theorem mem_power_series_map_range_iff {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem modular_component_coeff_mem (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (int_109 : ∀ n, PowerSeries.coeff n Z ∈ prime_complex_subring p) (n : ℕ) :
    PowerSeries.coeff n (modular_series_component k e₄ e₆ d Z) ∈ prime_complex_subring p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (prime_complex_subring p).subtype).range := fun e =>
    mem_power_series_map_range_iff.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := mem_power_series_map_range_iff.2 int_109
  revert n
  rw [← mem_power_series_map_range_iff]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem map_modular_component (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (modular_series_component k e₄ e₆ d Z) =
      modular_series_component k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [modular_series_component, map_neg, map_mul, hi]
  | 1 => simp only [modular_series_component, map_mul, map_pow, hi]
  | 2 => simp only [modular_series_component, map_neg, map_mul, map_pow, hi]

private theorem map_residue_pair_series (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (prime_complex_parameter p) = prime_complex_parameter p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (residue_pair_series_1 p v) = residue_pair_series_1 p ![s * v 0, v 1] := by
  have hζ : prime_complex_parameter p ^ p = 1 := by
    rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((prime_complex_parameter p ^ (v 0).val)⁻¹) = (prime_complex_parameter p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [residue_pair_series_1, residue_pair_series_1, map_mul, PowerSeries.map_C, residue_pair_series, residue_pair_series,
    map_residue_power_series, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem valuation_condition_holds_3 : torsion_coordinate_fourier_expansion := by
  intro k p _ v wed_100
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  obtain ⟨e₄, h₄⟩ := eisenstein_four_integral_modular_expansion p hp
  obtain ⟨e₆, h₆⟩ := eisenstein_six_integral_modular_expansion p hp
  obtain ⟨d, -, hd⟩ := inverse_discriminant_expansion p hp
  have h := modular_expansion_of_eisenstein_data k p v wed_100 e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (modular_series_component k e₄ e₆ d (residue_pair_series_1 p v)),
    modular_component_coeff_mem k p e₄ e₆ d _ (fun n => ?_), h.mdifferentiable_apply hp, fun τ => h τ⟩
  rw [residue_pair_series_1, PowerSeries.coeff_C_mul]
  exact scaled_residue_pair_coeff_mem p v wed_100 n

theorem polynomial_valuation_condition_holds_1 : torsion_fourier_coeff_galois_action := by
  intro k p _ v s σ β β' wed_100 hs hσ hβ hβ' n
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  obtain ⟨e₄, h₄⟩ := eisenstein_four_integral_modular_expansion p hp
  obtain ⟨e₆, h₆⟩ := eisenstein_six_integral_modular_expansion p hp
  obtain ⟨d, -, hd⟩ := inverse_discriminant_expansion p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have h_loc_23187 : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact wed_100 (funext fun i => by fin_cases i <;> simp [h_loc_23187, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), has_fourier_expansion_2 p p f γ →
      has_modular_expansion p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := has_modular_expansion.plane_interpolation_bound hp (toQ _ _ hβ) (modular_expansion_of_eisenstein_data k p v wed_100 e₄ e₆ d h₄ h₆ hd)
  have e₂ := has_modular_expansion.plane_interpolation_bound hp (toQ _ _ hβ') (modular_expansion_of_eisenstein_data k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← map_residue_pair_series p v s σ hσ, ← map_modular_component, PowerSeries.coeff_map]
  rfl

end Corollaries_1.IterateUpperBound
