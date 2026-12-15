module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

theorem weierstrass_meromorphic : weierstrass_periodicity_condition := by
  intro hP hD W L z w hz hw eva_108
  have hx : weierstrass_uniformization_coordinate W L z ≠ weierstrass_uniformization_coordinate W L w := by simpa [weierstrass_uniformization_coordinate] using eva_108
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 eva_108
  have h_le_7000 : W.toAffine.slope (weierstrass_uniformization_coordinate W L z) (weierstrass_uniformization_coordinate W L w) (weierstrass_period_function W L z)
      (weierstrass_period_function W L w) = (weierstrass_pair_value_1 L z w - W.a₁) / 2 := by
    have hdx : weierstrass_uniformization_coordinate W L z - weierstrass_uniformization_coordinate W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [weierstrass_uniformization_coordinate]
      ring
    have hdy : weierstrass_period_function W L z - weierstrass_period_function W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [weierstrass_period_function, weierstrass_uniformization_coordinate]
      ring
    rw [Affine.slope_of_X_ne hx, weierstrass_pair_value_1, hdx, hdy]
    field_simp
  rw [h_le_7000]
  constructor
  · simp only [weierstrass_uniformization_coordinate, Affine.addX, hP L z w hz hw eva_108, b₂]
    ring
  · simp only [weierstrass_uniformization_coordinate, weierstrass_period_function, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw eva_108, hP L z w hz hw eva_108, b₂]
    ring

end Corollaries_1
