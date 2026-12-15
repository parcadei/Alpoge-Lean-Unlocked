module
public import P.FinitePrimeConditionOfWeierstrass_M83014

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private lemma weierstrass_bezout_identity (A B : ℤ) (x : ℚ) :
    (12 * x ^ 2 + 16 * A) * weierstrass_coordinate_map A B ![x, 1] 0 -
      (3 * x ^ 3 - 5 * A * x - 27 * B) * weierstrass_coordinate_map A B ![x, 1] 1 =
        4 * (weierstrass_invariant A B : ℚ) := by
  simp only [weierstrass_coordinate_map, weierstrass_invariant, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma first_coord_ne_zero_of_second_eq_zero (A B : ℤ) (hD : weierstrass_invariant A B ≠ 0) (x : ℚ)
    (hV : weierstrass_coordinate_map A B ![x, 1] 1 = 0) : weierstrass_coordinate_map A B ![x, 1] 0 ≠ 0 := by
  intro hU
  have h := weierstrass_bezout_identity A B x
  rw [hU, hV] at h
  have : (weierstrass_invariant A B : ℚ) ≠ 0 := by exact_mod_cast hD
  exact this (by linarith)

private lemma weierstrass_coordinate_map_affine (A B : ℤ) (x : ℚ) :
    weierstrass_coordinate_map A B ![x, 1] 1 = 4 * (x ^ 3 + A * x + B) := by
  simp [weierstrass_coordinate_map]

private lemma weierstrass_first_coord_eq (A B : ℤ) (x : ℚ) :
    weierstrass_coordinate_map A B ![x, 1] 0 = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2 := by
  simp [weierstrass_coordinate_map]

private lemma equation_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (curve_of_invariants A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simp only [curve_of_invariants] at h1
  linear_combination h1

theorem weierstrass_polynomial_condition_holds_1 : weierstrass_polynomial_condition_11 := by
  intro A B hD P
  classical
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    change (2 • (0 : weierstrass_model A B)).xRep = (1 : ℚ) • weierstrass_coordinate_map A B (0 : weierstrass_model A B).xRep
    rw [smul_zero, Affine.Point.xRep_zero]
    ext i
    fin_cases i <;> simp [weierstrass_coordinate_map]
  · rw [two_nsmul, Affine.Point.xRep_some]
    have hy := equation_of_nonsingular h
    by_cases hn : y = (curve_of_invariants A B).toAffine.negY x y
    · have hy0 : y = 0 := by
        simp only [Affine.negY, curve_of_invariants] at hn
        linarith
      have hV : weierstrass_coordinate_map A B ![x, 1] 1 = 0 := by
        rw [weierstrass_coordinate_map_affine, ← hy, hy0]
        ring
      have hU := first_coord_ne_zero_of_second_eq_zero A B hD x hV
      refine ⟨(weierstrass_coordinate_map A B ![x, 1] 0)⁻¹, inv_ne_zero hU, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_eq h hn]
      ext i
      fin_cases i
      · simp [hU]
      · simp [hV]
    · have hy0 : y ≠ 0 := by
        intro hy0
        apply hn
        simp [Affine.negY, curve_of_invariants, hy0]
      have hV : weierstrass_coordinate_map A B ![x, 1] 1 ≠ 0 := by
        rw [weierstrass_coordinate_map_affine, ← hy]
        exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hy0)
      refine ⟨(weierstrass_coordinate_map A B ![x, 1] 1)⁻¹, inv_ne_zero hV, ?_⟩
      rw [Affine.Point.xRep_add_self_of_Y_ne h hn]
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [weierstrass_first_coord_eq, weierstrass_coordinate_map_affine]
        rw [eq_comm, inv_mul_eq_div]
        congr 1 <;> simp only [curve_of_invariants, b₂, b₄, b₆, b₈] <;> ring
      · simp [hV]

end Corollaries_1
