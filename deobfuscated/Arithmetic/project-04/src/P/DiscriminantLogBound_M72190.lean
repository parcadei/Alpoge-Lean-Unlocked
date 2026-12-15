module
public import P.DiscriminantRadicalLogEstimate_M86394
public import P.LargePrimeImageBoundContradiction_M17678

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Real

theorem discriminant_log_bound {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (h_le_2133 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (h_loc_2301 : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (h_loc_23654 : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  large_prime_image_bound_contradiction hd hA hp hh (discriminant_radical_log_estimate hd hA hp hh h_le_2133 hdisc h_loc_2301 h_loc_23654) himage

end Corollaries_1.SubspaceDegree
