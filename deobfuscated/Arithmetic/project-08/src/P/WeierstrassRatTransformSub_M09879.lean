module
public import P.WeierstrassTransformAdd_M72467

@[expose] public section

namespace Corollaries_1

open scoped Polynomial

theorem field_polynomial_identity_1 : weierstrass_cubic_derivative_decomposition := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have h_loc_21985 : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma rat_func_x_sub_const_ne_zero {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma weierstrass_transform_nat {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    weierstrass_transform (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := weierstrass_transform_polynomial (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem weierstrass_transform_cubic {L : Type} [Field L] (A B : L) :
    weierstrass_transform (weierstrass_rational_function_2 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold weierstrass_rational_function_2
  rw [weierstrass_transform_add, weierstrass_transform_add, weierstrass_transform_pow, weierstrass_transform_mul, weierstrass_transform_x,
    weierstrass_transform_const, weierstrass_transform_const]
  push_cast
  ring

theorem weierstrass_rat_transform_add {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    weierstrass_rat_transform A B (h + k) = weierstrass_rat_transform A B h + weierstrass_rat_transform A B k := by
  unfold weierstrass_rat_transform
  rw [weierstrass_transform_add]
  ring

theorem rat_transform_const_mul {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    weierstrass_rat_transform A B (RatFunc.C c * h) = RatFunc.C c * weierstrass_rat_transform A B h := by
  unfold weierstrass_rat_transform
  rw [weierstrass_transform_const_mul]
  ring

theorem weierstrass_rat_transform_sub {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    weierstrass_rat_transform A B (h - k) = weierstrass_rat_transform A B h - weierstrass_rat_transform A B k := by
  unfold weierstrass_rat_transform
  rw [weierstrass_transform_sub]
  ring

theorem weierstrass_rat_transform_sum {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    weierstrass_rat_transform A B (∑ i ∈ s, h i) = ∑ i ∈ s, weierstrass_rat_transform A B (h i) := by
  unfold weierstrass_rat_transform
  rw [weierstrass_transform_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem rational_function_field_criterion : weierstrass_rat_transform_identity := by
  intro L _ _ A B e
  have eva_108 := rat_func_x_sub_const_ne_zero e
  unfold weierstrass_rat_transform
  rw [weierstrass_derivation_div _ _ eva_108, weierstrass_transform_neg, weierstrass_transform_nat, weierstrass_transform_sub,
    weierstrass_transform_x, weierstrass_transform_const]
  unfold weierstrass_rational_function_2
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem weierstrass_rat_function_ne_zero {L : Type} [Field L] (A B : L) : weierstrass_rational_function_2 A B ≠ 0 := by
  have h : weierstrass_rational_function_2 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [weierstrass_rational_function_2, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem rational_polynomial_criterion : weierstrass_rational_function_condition := by
  intro L _ _ A B A' B' I U h_loc_18176 blo_104
  have hf := weierstrass_rat_function_ne_zero A B
  set J := weierstrass_transform I with h_loc_2352
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_loc_7129
  have hG : G ≠ 0 := by
    rw [← h_loc_18176]
    exact mul_ne_zero hf (pow_ne_zero 2 blo_104)
  have h_le_4780 : weierstrass_transform G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [h_loc_7129, weierstrass_transform_add, weierstrass_transform_add, weierstrass_transform_pow, weierstrass_transform_const_mul,
      weierstrass_transform_const]
    push_cast
    ring
  have hD := congrArg weierstrass_transform h_loc_18176
  rw [weierstrass_transform_mul, weierstrass_transform_pow, weierstrass_transform_cubic, h_le_4780] at hD
  have hJ2 : weierstrass_transform J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * weierstrass_rational_function_2 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ blo_104
    push_cast at hD
    linear_combination hD
  unfold weierstrass_rat_transform
  rw [weierstrass_transform_mul, weierstrass_derivation_div _ _ hG, weierstrass_transform_aeval, h_le_4780, hJ2]
  rw [← h_loc_18176]
  field_simp
  ring

end Corollaries_1
