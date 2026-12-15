module
public import P.InjectiveMapAffinePoint_M71264

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def point_x_coord : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def point_y : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def weierstrass_point_polynomial (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def linear_factor_product (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (point_x_coord T)) ^ 2

open Classical in
noncomputable def auxiliary_polynomial_of_finset (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, weierstrass_point_polynomial W (point_x_coord T) (point_y T) * ∏ T' ∈ S.erase T, (X - C (point_x_coord T')) ^ 2

open Classical in
private theorem translated_x_sum_identity {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (point_x_coord (.some u v h + .some x₀ y₀ hT) + point_x_coord (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (weierstrass_point_polynomial W x₀ y₀).eval u := by
  have eva_108 : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [point_x_coord, addX, slope_of_X_ne hx, negY, weierstrass_point_polynomial, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem linear_factor_product_eval_ne_zero (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ point_x_coord T) :
    (linear_factor_product S).eval u ≠ 0 := by
  simp only [linear_factor_product, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem sum_translated_x_identity (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ point_x_coord T) :
    2 * (∑ T ∈ S, point_x_coord (.some u v h + T)) * (linear_factor_product S).eval u = (auxiliary_polynomial_of_finset S).eval u := by
  have hsym : ∑ T ∈ S, point_x_coord (.some u v h + -T) = ∑ T ∈ S, point_x_coord (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have h_loc_7251 : ∀ T ∈ S, (point_x_coord (.some u v h + -T) + point_x_coord (.some u v h + T)) *
      (u - point_x_coord T) ^ 2 = (weierstrass_point_polynomial W (point_x_coord T) (point_y T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact translated_x_sum_identity h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [linear_factor_product, auxiliary_polynomial_of_finset, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - point_x_coord T') ^ 2) hT, ← mul_assoc, h_loc_7251 T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem linear_factor_product_map (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, point_x_coord (m T) = f (point_x_coord T)) (S : Finset W.toAffine.Point) :
    linear_factor_product (S.image m) = (linear_factor_product S).map f := by
  simp only [linear_factor_product, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem auxiliary_polynomial_map (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, point_x_coord (m T) = f (point_x_coord T))
    (hy : ∀ T, point_y (m T) = f (point_y T)) (S : Finset W.toAffine.Point) :
    auxiliary_polynomial_of_finset (S.image m) = (auxiliary_polynomial_of_finset S).map f := by
  subst hW
  simp only [auxiliary_polynomial_of_finset, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, weierstrass_point_polynomial, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end Corollaries_1
