module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private theorem two_cubic_shift (W : WeierstrassCurve ℂ) (X : ℂ) :
    twoCubic_1 W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [twoCubic_1, c₄, c₆]
  ring

private theorem affine_equation_iff_square_eq_cubic (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = twoCubic_1 W x := by
  rw [Affine.equation_iff]
  simp only [twoCubic_1, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem period_invariant_eq_discriminant_1 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) : period_invariant L = W.Δ := by
  rw [period_invariant, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem deriv_weierstrass_p_sq_eq_cubic {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = twoCubic_1 W (weierstrass_uniformization_coordinate W L z) := by
  rw [L.derivWeierstrassP_sq z hz, weierstrass_uniformization_coordinate, two_cubic_shift, hL.1, hL.2]

private theorem period_coordinates_derivative_identity (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * weierstrass_period_function W L z + W.a₁ * weierstrass_uniformization_coordinate W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [weierstrass_period_function]
  ring

theorem meromorphic_weierstrass_identity_1 : meromorphic_period_condition := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := period_invariant_eq_discriminant_1 hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, affine_equation_iff_square_eq_cubic,
      period_coordinates_derivative_identity, deriv_weierstrass_p_sq_eq_cubic hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : weierstrass_uniformization_coordinate W L z = x := by
    rw [weierstrass_uniformization_coordinate, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [deriv_weierstrass_p_sq_eq_cubic hL hz, hx, (affine_equation_iff_square_eq_cubic W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [weierstrass_period_function, hx, hz']
    ring
  · have hnx : weierstrass_uniformization_coordinate W L (-z) = x := by rw [weierstrass_uniformization_coordinate, L.weierstrassP_neg, ← weierstrass_uniformization_coordinate, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [weierstrass_period_function, hnx, L.derivWeierstrassP_neg, hz']
    ring

end Corollaries_1
