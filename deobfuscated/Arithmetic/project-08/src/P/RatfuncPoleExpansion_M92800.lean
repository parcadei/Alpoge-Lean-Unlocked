module
public import P.WeierstrassTransform_M74803
public import P.WeierstrassTransformAdd_M72467

@[expose] public section

namespace Corollaries_1

noncomputable def sequence_rational_function {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  weierstrass_rational_function_2 A B * weierstrass_transform (weierstrass_rational_function A B p x) ^ 2 -
    (weierstrass_rational_function A B p x ^ 3 + RatFunc.C (weierstrass_a_expression A p x) * weierstrass_rational_function A B p x +
      RatFunc.C (weierstrass_ab_expression A B p x))

theorem rational_condition_iff_zero {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    division_sequence_condition A B p x ↔ sequence_rational_function A B p x = 0 := by
  rw [sequence_rational_function, sub_eq_zero]
  rfl

theorem ratfunc_pole_expansion {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    weierstrass_transform (weierstrass_rational_function A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [weierstrass_rational_function, weierstrass_transform_add, weierstrass_transform_x, weierstrass_transform_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : weierstrass_transform (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [weierstrass_transform_sub, weierstrass_transform_x, weierstrass_transform_const, sub_zero]
  rw [weierstrass_transform_add, weierstrass_derivation_div _ _ hs, h2, weierstrass_derivation_div _ _ (pow_ne_zero 2 hs),
    weierstrass_transform_const, weierstrass_transform_const, weierstrass_transform_pow, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end Corollaries_1
