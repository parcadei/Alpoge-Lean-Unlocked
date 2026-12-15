module
public import P.ResidueFourierCoefficient_M33339

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Complex
open scoped UpperHalfPlane

namespace residue_class_eisenstein_fourier_expansion

noncomputable def upper_half_plane_mul_add_div (p d c : ℕ) (τ : ℍ) (hp : 0 < p) (hd : 0 < d) : ℍ :=
  ⟨((d : ℂ) * τ + c) / p, by
    have : (((d : ℂ) * τ + c) / p).im = d * τ.im / p := by
      simp [Complex.div_natCast_im]
    rw [this]; exact div_pos (mul_pos (by exact_mod_cast hd) τ.im_pos) (by exact_mod_cast hp)⟩

lemma coe_scaled_translate (p d c : ℕ) (τ : ℍ) (hp : 0 < p) (hd : 0 < d) :
    (upper_half_plane_mul_add_div p d c τ hp hd : ℂ) = ((d : ℂ) * τ + c) / p := rfl

lemma q_parameter_shift_eq_character_mul (p d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ) (hd : 0 < d) (r : ℕ) :
    cexp (2 * Real.pi * I * upper_half_plane_mul_add_div p d b.val τ (Fact.out : p.Prime).pos hd) ^ r =
      ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r) := by
  have hb : b * (r : ZMod p) = (((b.val * r : ℕ) : ℤ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [hb, ZMod.stdAddChar_coe, Function.Periodic.qParam, coe_scaled_translate, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma inverse_q_factor_expansion (p k d : ℕ) [Fact p.Prime] (b : ZMod p) (τ : ℍ) (hd : 0 < d) :
    (∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      ∑' j : ℤ, ((p : ℂ) ^ k)⁻¹ *
        (1 / ((upper_half_plane_mul_add_div p d b.val τ (Fact.out : p.Prime).pos hd : ℂ) + j) ^ k) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective (fun j : ℤ => (b.val : ℤ) + p * j) := by
    intro i j h
    exact mul_left_cancel₀ hp0 (by simpa using h)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun j => ?_
    have hcast : (((b.val : ℤ) + p * j : ℤ) : ZMod p) = b := by
      push_cast; simp
    simp only [hcast, ↓reduceIte, coe_scaled_translate]
    push_cast
    have e : (d : ℂ) * τ + ((b.val : ℂ) + p * j) = p * (((d : ℂ) * τ + b.val) / p + j) := by
      field_simp; ring
    rw [e, mul_pow, mul_inv, one_div]
  · intro n hn
    have hn' : (n : ZMod p) = b := by
      by_contra h; exact hn (by simp [h])
    have : ((n : ℤ) : ZMod p) = ((b.val : ℤ) : ZMod p) := by simpa using hn'
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm
    exact ⟨j, by simp only; linarith⟩

end residue_class_eisenstein_fourier_expansion

open residue_class_eisenstein_fourier_expansion in
theorem torsion_series_term : residue_class_eisenstein_fourier_expansion := by
  intro p k d _ b τ hk hd
  set z := upper_half_plane_mul_add_div p d b.val τ (Fact.out : p.Prime).pos hd
  have local_valuation_transfer_of_variable_family := EisensteinSeries.qExpansion_identity (k := k - 1) (by omega) z
  rw [show k - 1 + 1 = k by omega] at local_valuation_transfer_of_variable_family
  have hs : Summable fun r : ℕ => (r : ℂ) ^ (k - 1) * cexp (2 * Real.pi * I * z) ^ r := by
    simpa using _root_.summable_pow_mul_cexp (k - 1) 1 z
  have h := (hs.hasSum.mul_left ((-2 * Real.pi * I) ^ k / (k - 1).factorial)).mul_left
    (((p : ℂ) ^ k)⁻¹)
  rw [inverse_q_factor_expansion p k d b τ hd, tsum_mul_left, local_valuation_transfer_of_variable_family]
  convert h using 1
  funext r
  rw [q_parameter_shift_eq_character_mul p d b τ hd r]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

end w_arith.Variants_1.is_surjective_mod_prime
