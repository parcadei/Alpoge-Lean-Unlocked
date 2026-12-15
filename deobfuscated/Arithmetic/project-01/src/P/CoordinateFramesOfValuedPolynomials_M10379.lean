import P.AnalyticGroupCoordinatesAtOne_M68290
import P.ExistsMonicDivisionDegreeBound_M01178

noncomputable section

open MvPolynomial SmoothHypersurfaces_1 ProjectiveVarieties_1.GeneralTypeCase_1

namespace ProjectiveVarieties_1.G

open half_support_integral in
theorem coordinate_frames_of_valued_polynomials : ValuedPolynomialConditions → CoordinateFrameHypotheses := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, homogeneous_relation_matrix⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 homogeneous_relation_matrix
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (exists_monic_division_degree_bound n0).2 (homogeneous_relation_matrix j)⟩, fun l n =>
    ⟨fun q => (k l (valuation_bound_of_canonical_data homogeneous_relation_matrix n q)).1, fun B' d' q => (k l (valuation_bound_of_canonical_data homogeneous_relation_matrix n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (exists_monic_division_degree_bound n0).2 (homogeneous_relation_matrix j), (dvd_of_locally_bounded_ratio (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((dvd_of_locally_bounded_ratio (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, valuation_bound_of_canonical_data homogeneous_relation_matrix n q]), r⟩

end ProjectiveVarieties_1.G
