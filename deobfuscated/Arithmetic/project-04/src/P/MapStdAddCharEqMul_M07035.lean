module
public import P.ResidueFourierCoefficient_M33339

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

namespace galois_action_on_fourier_coeff

theorem map_std_add_char_eq_mul {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p)
    (h : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t) (x : ZMod p) :
    σ (ZMod.stdAddChar x) = ZMod.stdAddChar (t * x) := by
  have hx : ZMod.stdAddChar x = ZMod.stdAddChar (1 : ZMod p) ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, h, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end galois_action_on_fourier_coeff

theorem fourier_coeff_galois_action : galois_action_on_fourier_coeff := by
  intro p k _ σ t ht a m
  have hz := galois_action_on_fourier_coeff.map_std_add_char_eq_mul σ t ht
  unfold residue_fourier_coefficient
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs with hm ha
  · simp only [map_mul, map_neg, map_inv₀, map_natCast, map_sum, map_ratCast, hz, mul_neg, mul_assoc]
  · exact map_zero σ
  · simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, map_add, map_neg, map_one, apply_ite σ,
      map_zero, hz, mul_neg, mul_assoc]

end w_arith.Variants_1.is_surjective_mod_prime
