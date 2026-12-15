import P.AevalPderivPolynomialAeval_M24923

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1)

theorem exists_plane_coordinates {R : Type} [CommRing R] {k : ℕ} (hk : 0 < k) (e : PairedCoordinateIndices k → R) : ∃ E : R[X],
    ∀ (ρ : R →+* ℂ) (d : ℕ) (u : GaloisEquivariantPlaneData k d) (T : ℂ), u.1 = ρ ∘ e → (u.F T).natDegree = k →
      (E.eval₂ ρ T ≠ 0 ↔ (u.F T).Separable) := by
  let F : R[X][X] := X ^ k - C (X ^ (k + 1)) + ∑ p : PairedCoordinateIndices k, C (C (e p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)
  refine ⟨resultant F F.derivative k (k - 1), fun ρ d u T hu hd => ?_⟩
  have hF : F.map (eval₂RingHom ρ T) = u.F T := by
    simp only [F, GaloisEquivariantPlaneData.F, hu, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C, coe_eval₂RingHom, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Function.comp]
  have h0 : u.F T ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ hk)
  rw [← coe_eval₂RingHom, ← resultant_map_map, ← derivative_map, hF]
  generalize u.F T = q at hd h0
  rw [← hd, ← natDegree_derivative, Ne, resultant_eq_zero_iff, separable_def]
  simp [h0]

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
